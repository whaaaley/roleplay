package runner

import (
	"context"
	"maps"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/whaaaley/roleplay/src/program"
)

const booking = `table Booking
  owner: User
  name: text(1 to 9)
  seats: number(1 to 20)
  taken: number(0 to 20)
  note: text(0 to 9)
  unique(name)

  can
    read: owner
    add: owner
    edit(taken): owner
    remove: owner`

const takeSeats = `procedure takeSeats(id: Booking.id, taken: Booking.taken)
  fails: "Failed to take the seats."
  atMost: 2 each hour
  only: edits Booking where { id }
  const found = read Booking where { id } pick { seats }
  if (found == Nothing) return NotFound
  if (taken > found.seats) return Refused "There aren't that many seats."
  save found with { taken: taken }
  return Done`

const open = `procedure open(name: Booking.name)
  fails: "Failed to add the booking."
  only: adds Booking
  const found = read Booking where { name } pick { id }
  if (found != Nothing) return Refused "There is one."
  save new Booking { owner: me, name, seats: 1, taken: 0, note: "" }
  return Done`

// booked has Mia with a booking of four seats.
func booked(t *testing.T) *session {
	s := start(t)
	for _, entry := range []string{booking, takeSeats, open,
		`const mia = new User { name: "Mia" }`, "save mia",
		`const ana = new User { name: "Ana" }`, "save ana",
		`const booking = new Booking { owner: mia, name: "Boat", seats: 4, taken: 0, note: "old" }`, "save booking",
	} {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	return s
}

// changes sets a field of the first booking, as if somebody else had done it.
func (s *session) changes(name string, is any) {
	at := key{s.booking(), 1}
	one := s.runner.store.rows[at]
	one.fields = maps.Clone(one.fields)
	one.fields[name] = is
	s.runner.store.put(one)
}

func (s *session) booking() *program.Table {
	for at := range s.runner.store.rows {
		if at.of.Name == "Booking" {
			return at.of
		}
	}
	return nil
}

// says runs an expect about what comes back.
func (s *session) says(ask, answer string) {
	s.Helper()
	s.Run(ask, func(t *testing.T) {
		if err := s.run("print(" + ask + ")"); err != nil {
			t.Fatal(err)
		}
		if got := s.runner.tools.(*heard).last; got != answer {
			t.Errorf("got %s, want %s", got, answer)
		}
	})
}

// heard keeps what was printed last.
type heard struct{ last string }

func (h *heard) Print(text string) error { h.last = text; return nil }

func TestSomebodyElseIsFaster(t *testing.T) {
	user := func(s *session, number int64) key {
		for at := range s.runner.store.rows {
			if at.of.Name == "User" {
				return key{at.of, number}
			}
		}
		return key{}
	}
	tests := []struct {
		name    string
		meddle  func(s *session, time int)
		ask     string
		answer  string
		starts  int
		look    string
		remains string
	}{
		{"nothing changes", func(*session, int) {}, "mia asks takeSeats(booking.id, 4)", "Done", 1, "read Booking where { id: booking.id } pick { taken }", "{ taken: 4 }"},
		{"what was read has changed once", func(s *session, time int) { s.changes("seats", int64(2)) }, "mia asks takeSeats(booking.id, 4)", `Refused "There aren't that many seats."`, 1, "read Booking where { id: booking.id } pick { seats, taken }", "{ seats: 2, taken: 0 }"},
		{"it still fits after the change", func(s *session, time int) { s.changes("seats", int64(3)) }, "mia asks takeSeats(booking.id, 3)", "Done", 2, "read Booking where { id: booking.id } pick { seats, taken }", "{ seats: 3, taken: 3 }"},
		{"a field that nobody read has changed", func(s *session, time int) { s.changes("note", "new") }, "mia asks takeSeats(booking.id, 4)", "Done", 1, "read Booking where { id: booking.id } pick { note, taken }", `{ note: "new", taken: 4 }`},
		{"the right is gone", func(s *session, time int) { s.changes("owner", user(s, 2)) }, "mia asks takeSeats(booking.id, 4)", "NotFound", 1, "read Booking where { id: booking.id } pick { taken }", "{ taken: 0 }"},
		{"the row is gone", func(s *session, time int) { s.runner.store.remove(key{s.booking(), 1}) }, "mia asks takeSeats(booking.id, 4)", "NotFound", 1, "count Booking", "0"},
		{"it changes each time", func(s *session, time int) { s.changes("seats", int64(10+time)) }, "mia asks takeSeats(booking.id, 4)", `Failed "Failed to take the seats."`, 3, "read Booking where { id: booking.id } pick { seats, taken }", "{ seats: 13, taken: 0 }"},
		{"what wasn't there is there now", func(s *session, time int) { s.changes("name", "Hut") }, `mia asks open("Hut")`, `Refused "There is one."`, 1, "count Booking", "1"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			s := booked(t)
			s.runner.tools = &heard{}
			starts := 0
			s.runner.between = func() { starts++; test.meddle(s, starts) }
			s.says(test.ask, test.answer)
			s.runner.between = nil
			if starts != test.starts {
				t.Errorf("it came to the write %d times, and should have %d times", starts, test.starts)
			}
			s.says(test.look, test.remains)
		})
	}
}

const longest = `table Page
  body: text(0 to 60000)

  can
    read: anyone
    add: anyone`

func TestRequestsThatCountTakeMemoryUntilTheyAreOld(t *testing.T) {
	s := booked(t)
	s.runner.tools = &heard{}
	often := strings.Replace(strings.Replace(takeSeats, "2 each hour", "1000 each hour", 1), "takeSeats", "takeMany", 1)
	if err := s.run(often); err != nil {
		t.Fatal(err)
	}
	s.runner.Room = s.runner.held + s.runner.store.size + 30_000
	many := 0
	for ; many < 1000; many++ {
		if err := s.run("mia asks takeMany(booking.id, 1)"); err != nil {
			break
		}
	}
	if many < 50 || many > 300 {
		t.Errorf("%d requests fit into 30,000 bytes", many)
	}
	s.runner.now += 3_600_000
	s.runner.Room *= 2
	s.says("mia asks takeMany(booking.id, 1)", "Done")
	if left := len(s.runner.store.counted); left != 1 {
		t.Errorf("%d requests are kept, and only the last one is younger than an hour", left)
	}
}

func TestRowsAndRequestsShareTheRoom(t *testing.T) {
	for _, room := range []struct {
		bytes int
		fits  bool
	}{{16_000, false}, {40_000, true}} {
		s := start(t)
		for _, entry := range []string{
			"table Page\n  body: text(0 to 60000)\n\n  can\n    read: anyone\n    add: signedIn",
			"procedure fill()\n  fails: \"No.\"\n  atMost: 1000 each day\n  only: adds Page\n  save new Page { body: \"" + strings.Repeat("a", 5000) + "\" }\n  return Done",
			`const mia = new User { name: "Mia" }`, "save mia", "mia asks fill()",
		} {
			if err := s.run(entry); err != nil {
				t.Fatal(err)
			}
		}
		one := s.runner.store.counted[0]
		for len(s.runner.store.counted) < 100 {
			s.runner.store.counted = append(s.runner.store.counted, one)
		}
		// The row and what is kept of the request take about 10,000 each, the row while it waits as well.
		s.runner.Room = s.runner.held + s.runner.store.size + 10_000 + room.bytes
		if err := s.run("mia asks fill()"); (err == nil) != room.fits {
			t.Errorf("with %d bytes left: %v", room.bytes, err)
		}
	}
}

func TestThePlanCountsAsMemory(t *testing.T) {
	s := start(t)
	for _, entry := range []string{longest,
		"procedure fill(body: text(0 to 50000))\n  fails: \"No.\"\n  only: adds Page limit 3\n  const found = count Page where { body }\n" +
			"  together\n    for (n of [1, 2, 3])\n      save new Page { body: body + asText(n) }\n  return Done",
	} {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	kept := 0
	s.runner.between = func() { kept = s.runner.kept }
	if err := s.run(`visitor asks fill("` + strings.Repeat("a", 50_000) + `")`); err != nil {
		t.Fatal(err)
	}
	if kept < 150_000 {
		t.Errorf("three pages of 50,000 letters wait for the write, and only %d bytes are counted", kept)
	}
	if s.runner.kept != 0 {
		t.Errorf("%d bytes are still counted after the request", s.runner.kept)
	}
}

func TestCopiesOfAnAnswerArePaidForFirst(t *testing.T) {
	r := New(silent{})
	r.ctx, r.left = context.Background(), 200_000
	table := &program.Table{Name: "Seat", Fields: []program.Field{{Name: "row", Kind: program.Number{Low: 0, High: 9}}}}
	seat := func(n int64) row { return row{key: key{table, 1}, fields: map[string]any{"row": n}} }
	w := watch{before: empty(), after: empty()}
	w.before.put(seat(1))
	w.after.put(seat(2))
	items := make([]any, 5000)
	for i := range items {
		items[i] = int64(2)
	}
	w.answers = []any{r.listed(items)}
	// One line looks at the first value of the answer alone, so that the lines themselves take little work.
	w.lines = []program.Step{program.Expect{Holds: program.Compare{Sign: "==", Left: program.First{Of: program.Ask{}}, Right: program.FixedNumber{Is: 2}}}}
	w.lines = append(w.lines, program.Expect{Holds: program.Compare{Sign: "==", Left: program.Find{How: "count", Table: table, Free: true, Where: []program.Pair{{Name: "row", Is: program.FixedNumber{Is: 2}}}}, Right: program.FixedNumber{Is: 1}}})
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	func() {
		if err := r.trying(func() { r.unnoticed(w, seat(2), seat(1), table.Fields[0]) }); err == nil {
			t.Error("5,000 copies of 5,000 values went through")
		}
	}()
	runtime.ReadMemStats(&after)
	if made := after.TotalAlloc - before.TotalAlloc; made > 10_000_000 {
		t.Errorf("it made %d bytes before it was stopped", made)
	}
}

// changed is a request that set the row of a seat from 1 to 2, with these lines below it.
func changed(lines ...program.Step) (watch, row, row, program.Field) {
	table := &program.Table{Name: "Seat", Fields: []program.Field{{Name: "row", Kind: program.Number{Low: 0, High: 9}}}}
	seat := func(n int64) row { return row{key: key{table, 1}, fields: map[string]any{"row": n}} }
	w := watch{before: empty(), after: empty(), lines: lines}
	w.before.put(seat(1))
	w.after.put(seat(2))
	return w, seat(2), seat(1), table.Fields[0]
}

func TestALineWithoutRoomNoticesNothing(t *testing.T) {
	r := New(silent{})
	r.ctx, r.left = context.Background(), enough
	// It is true whatever the row is, and takes 50,000 bytes.
	long := program.FixedText{Is: strings.Repeat("a", 25_000)}
	w, now, old, field := changed(program.Expect{Holds: program.Compare{Sign: "!=", Left: program.Join{Left: long, Right: long}, Right: long}})
	if !r.unnoticed(w, now, old, field) {
		t.Error("a line that is always true notices a change")
	}
	r.Room = 20_000
	err := r.trying(func() { r.unnoticed(w, now, old, field) })
	if failed, ours := err.(Failed); !ours || !failed.limit {
		t.Errorf("without room for the line, the test goes on: %v", err)
	}
}

func TestCopiesForAReplayNeedRoom(t *testing.T) {
	for name, fill := range map[string]func(*Runner, *watch){
		"many names": func(r *Runner, _ *watch) {
			for slot := range 10_000 {
				r.values[program.Slot(slot+1)], r.sizes[program.Slot(slot+1)] = int64(1), 0
			}
		},
		"many rows": func(_ *Runner, w *watch) {
			other := &program.Table{Name: "Other"}
			for n := range 10_000 {
				w.after.put(row{key: key{other, int64(n)}})
			}
		},
	} {
		t.Run(name, func(t *testing.T) {
			r := New(silent{})
			r.ctx, r.left = context.Background(), enough
			w, now, old, field := changed()
			fill(r, &w)
			r.Room = 100_000
			var before, after runtime.MemStats
			runtime.ReadMemStats(&before)
			err := r.trying(func() { r.unnoticed(w, now, old, field) })
			runtime.ReadMemStats(&after)
			if failed, ours := err.(Failed); !ours || !failed.limit {
				t.Errorf("it went through: %v", err)
			}
			if made := after.TotalAlloc - before.TotalAlloc; made > 100_000 {
				t.Errorf("%d bytes were made before it was stopped", made)
			}
		})
	}
}

func TestWhatWasThereBeforeIsLetGo(t *testing.T) {
	s := booked(t)
	drop := strings.NewReplacer("takeSeats", "drop", ", taken: Booking.taken", "", "edits", "removes", "  if (taken > found.seats) return Refused \"There aren't that many seats.\"\n", "", "save found with { taken: taken }", "remove found").Replace(takeSeats)
	if err := s.run(drop); err != nil {
		t.Fatal(err)
	}
	s.runner.tools = &heard{}
	s.says("mia asks takeSeats(booking.id, 5)", `Refused "There aren't that many seats."`)
	if s.runner.began != nil {
		t.Error("a refused request keeps the rows as they were before it")
	}
	s.says("mia asks drop(booking.id)", "Done")
	if s.runner.began != nil || s.runner.last.given != nil {
		t.Error("a request keeps the rows as they were before it, with the one that it removed")
	}
	at := `test "It goes"
  const mia = new User { name: "Mia" }
  save mia
  const booking = new Booking { owner: mia, name: "Boat", seats: 4, taken: 0, note: "old" }
  save booking
  expect mia asks drop(booking.id) == Done
  expect read Booking where { id: booking.id } == Nothing`
	if err := s.run(at); err != nil {
		t.Fatal(err)
	}
	if s.runner.began != nil || s.runner.watch != nil || s.runner.last.given != nil {
		t.Error("a test keeps its rows after its end")
	}
}

func TestACopyWithoutRowsNeedsRoomToo(t *testing.T) {
	r := New(silent{})
	r.ctx, r.left, r.Room = context.Background(), enough, 100_000
	for range 10_000 {
		r.store.next(&program.Table{Name: "Seat"})
	}
	err := r.trying(func() { r.clone(r.store) })
	if failed, ours := err.(Failed); !ours || !failed.limit {
		t.Errorf("a copy with 10,000 last numbers fits into 100,000 bytes: %v", err)
	}
}

// TestCasesLeaveRoomForWhatIsHeld tries cases while a long text already has a name. What it takes isn't free for them.
func TestCasesLeaveRoomForWhatIsHeld(t *testing.T) {
	s := start(t)
	for _, entry := range []string{"function long(xs: number(0 to 9)[0 to 10000]) gives number(0 to 10000)\n  return length(xs)", `const held = "` + strings.Repeat("a", 500_000) + `"`} {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	s.runner.Room = s.runner.held + 300_000
	for many, fits := range map[string]bool{"1000": true, "3500": false, "5000": false} {
		err := s.run("test \"T\"\n  given xs: number(0 to 9)[" + many + " to " + many + "]\n\n  expect long(xs) != 1")
		if fits && err != nil || !fits && (err == nil || !strings.Contains(err.Error(), "more doesn't fit in")) {
			t.Errorf("a list of %s gives %v", many, err)
		}
	}
}

// TestACaseIsHeldWhileItRuns changes a long text that was made up, and then needs room for another. The row as it was made stays for the next try, so there isn't room for all three.
func TestACaseIsHeldWhileItRuns(t *testing.T) {
	for room, fits := range map[int]bool{280_000: false, 400_000: true} {
		s := start(t)
		for _, entry := range []string{
			"use memory for read, save",
			"table Page\n  words: text(20000 to 20001)\n\n  can\n    read: anyone\n    edit(words): anyone",
			"procedure rewrite(id: Page.id, newWords: Page.words)\n  fails: \"No.\"\n  only: edits Page where { id }\n\n  const found = read Page where { id } pick { words }\n  if (found == Nothing) return NotFound\n  save found with { words: newWords }\n  return Done",
		} {
			if err := s.run(entry); err != nil {
				t.Fatal(err)
			}
		}
		s.runner.Room = s.runner.held + s.runner.store.size + room
		err := s.run("test \"T\"\n  given page: Page, asker: User, newWords: Page.words\n\n  const answer = asker asks rewrite(page.id, newWords)\n\n  expect answer == Done\n  expect read Page where { id: page.id } == page with { words: newWords }")
		if fits && err != nil || !fits && (err == nil || !strings.Contains(err.Error(), "more doesn't fit in")) {
			t.Errorf("with room for %d bytes it gives %v", room, err)
		}
	}
}

// TestSmallerCasesNeedRoomBesideTheFirst makes a case with a long list smaller. While that is tried, both lists are there, so without room for two the first one is shown.
func TestSmallerCasesNeedRoomBesideTheFirst(t *testing.T) {
	for room, smaller := range map[int]bool{500_000: false, 900_000: true} {
		s := start(t)
		if err := s.run("function long(xs: number(0 to 9)[0 to 10000]) gives number(0 to 10000)\n  return length(xs)"); err != nil {
			t.Fatal(err)
		}
		s.runner.Room = s.runner.held + s.runner.store.size + room
		err := s.run("test \"T\"\n  given xs: number(0 to 9)[2000 to 2000]\n\n  expect long(xs) == 1")
		failed, ours := err.(Failed)
		if !ours || failed.Case == nil {
			t.Fatalf("with room for %d bytes it gives %v", room, err)
		}
		shown := strings.Join(failed.Case.Show(nil), "\n")
		if count := strings.Count(shown, "0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0"); count > 0 != smaller {
			t.Errorf("with room for %d bytes it shows %.200s", room, shown)
		}
	}
}

// TestSmallerCasesCountTheSmallestSoFar makes a list shorter first, which there is room for. To change what is in it, the first list, the shorter one and the new one have to fit in together.
func TestSmallerCasesCountTheSmallestSoFar(t *testing.T) {
	for room, plain := range map[int]bool{380_000: false, 600_000: true} {
		s := start(t)
		if err := s.run("function long(xs: number(0 to 9)[0 to 10000]) gives number(0 to 10000)\n  return length(xs)"); err != nil {
			t.Fatal(err)
		}
		r := s.runner
		kind := program.List{Of: program.Number{High: 9}, Low: 1000, High: 2000}
		test := program.Test{Title: "T", Given: []program.Parameter{{Name: "xs", Slot: 900, Kind: kind}}, Steps: []program.Step{program.Expect{Holds: program.FixedBoolean{}, Line: 1}}}
		r.ctx, r.left, r.hunt = context.Background(), enough, &hunt{reached: map[int]bool{}, at: 1}
		r.Room = room
		items := make([]any, 2000)
		for i := range items {
			items[i] = int64(5)
		}
		err := r.trying(func() {
			r.shrinks(test, &maker{run: r, Hints: Hint(test)}, example{store: empty(), given: []any{r.listed(items)}}, 0, Failed{Says: "no"})
		})
		failed, ours := err.(Failed)
		if !ours || failed.Case == nil {
			t.Fatalf("with room for %d bytes it gives %v", room, err)
		}
		shown := strings.Join(failed.Case.Show(nil), "\n")
		if strings.Count(shown, ",") != 999 || strings.Contains(shown, "0, 0, 0") != plain {
			t.Errorf("with room for %d bytes it shows %d items, %.100s", room, strings.Count(shown, ",")+1, shown)
		}
	}
}

// TestAShorterListLetsGoOfTheRest makes a list of long texts shorter. What was left out can't be reached from the new list, so its memory is free once the first list is gone, as it is counted.
func TestAShorterListLetsGoOfTheRest(t *testing.T) {
	r := New(silent{})
	r.ctx, r.left, r.hunt = context.Background(), enough, &hunt{reached: map[int]bool{}}
	kind := program.List{Of: program.Text{High: 100_000}, Low: 1, High: 50}
	items := make([]any, 50)
	for i := range items {
		items[i] = strings.Repeat("b", 100_000)
	}
	m, shorter := &maker{run: r, Hints: Hint(program.Test{})}, 0
	for is := range m.plainer(kind, r.listed(items)) {
		if one := is.(list); len(one.items) < len(items) {
			shorter++
			if all := one.items[:cap(one.items)]; slices.ContainsFunc(all[len(one.items):], func(is any) bool { return is != nil }) {
				t.Errorf("a list of %d still holds %d more", len(one.items), len(all)-len(one.items))
			}
		}
	}
	if shorter != 3 {
		t.Errorf("there are %d shorter lists", shorter)
	}
	// Without room for a copy, none is made.
	r.Room = 50
	for range m.plainer(kind, r.listed(items)) {
		t.Fatal("a copy is made without room for it")
	}
}

// TestATryLetsGoOfItsNames looks at what is left of a try once its memory counts as free.
func TestATryLetsGoOfItsNames(t *testing.T) {
	r := New(silent{})
	r.ctx, r.left, r.hunt = context.Background(), enough, &hunt{reached: map[int]bool{}}
	if err := r.trial(program.Test{Steps: []program.Step{program.Const{Slot: 1, Is: program.FixedText{Is: strings.Repeat("a", 1000)}}}}, example{store: empty()}); err != nil || len(r.values) != 1 {
		t.Fatalf("it gives %v, with %d names", err, len(r.values))
	}
	r.forgets()
	if len(r.values) > 0 || len(r.sizes) > 0 || r.held > 0 {
		t.Errorf("%d names stay, and count %d bytes", len(r.values), r.held)
	}
}

// TestACopyOfACaseNeedsRoomFirst has a case whose rows fit once and not twice. That is noticed before they are copied.
func TestACopyOfACaseNeedsRoomFirst(t *testing.T) {
	r := New(silent{})
	r.ctx, r.left, r.hunt = context.Background(), enough, &hunt{reached: map[int]bool{}}
	one := example{store: empty()}
	table := &program.Table{Name: "Seat"}
	for range 10_000 {
		one.store.put(row{key: one.store.next(table)})
	}
	r.Room = one.takes() + one.store.copies()/2
	if err := r.trial(program.Test{}, one); !tight(err) || len(r.store.rows) > 0 {
		t.Errorf("it gives %v, with %d rows copied", err, len(r.store.rows))
	}
}

// tight says whether the error is about too little memory or too much work.
func tight(err error) bool {
	failed, ours := err.(Failed)
	return ours && failed.limit
}

func TestAStoppedRequestLetsGoOfWhatWasGiven(t *testing.T) {
	s := start(t)
	if err := s.run("procedure long(body: text(0 to 60000))\n  who: anyone\n  fails: \"No.\"\n  return { body: body + body + body }"); err != nil {
		t.Fatal(err)
	}
	s.runner.Room = 150_000
	if err := s.run(`visitor asks long("` + strings.Repeat("a", 50_000) + `")`); !tight(err) {
		t.Fatal("it had room:", err)
	}
	if s.runner.last.given != nil {
		t.Error("what was given is kept after the request was stopped")
	}
}

func TestOldRequestsLetGoOfTheirMemory(t *testing.T) {
	procedure := &program.Procedure{Each: 1000}
	all := make([]counted, 5000)
	for i := range all {
		all[i] = counted{procedure: procedure, at: moment(i)}
	}
	left := young(all, 5990)
	if len(left) != 9 || cap(left) != 10 {
		t.Errorf("%d are left, with room for %d", len(left), cap(left))
	}
}

func TestAWatchKeepsWhatWasThereBefore(t *testing.T) {
	r := New(silent{})
	r.ctx, r.left, r.watching = context.Background(), enough, true
	seat := &program.Table{Name: "Seat"}
	for n := range 1000 {
		r.store.put(row{key: key{seat, int64(n)}, fields: map[string]any{"name": strings.Repeat("a", 100)}})
	}
	r.store.counted = make([]counted, 1000)
	before := r.store
	r.watched(func() any { r.store = empty(); return outcome{is: "Done"} })
	if least := before.size + 1000*countedSize + 1000*copySpot; r.kept < least {
		t.Errorf("%d bytes are counted, and %d are held", r.kept, least)
	}
	r.watch = nil
}

func TestAnotherTextOfTheSameLengthCountsToo(t *testing.T) {
	seat := &program.Table{Name: "Seat"}
	named := func(letter string) row {
		return row{key: key{seat, 1}, fields: map[string]any{"name": strings.Repeat(letter, 50_000)}}
	}
	r := New(silent{})
	r.ctx, r.left, r.watching = context.Background(), enough, true
	r.store.put(named("a"))
	r.watched(func() any { r.store = r.store.copy(); r.store.put(named("b")); return outcome{is: "Done"} })
	if r.kept < 50_000 {
		t.Errorf("the text before the change is held, and only %d bytes are counted", r.kept)
	}
	w := *r.watch
	r.watch, r.watching, r.kept = nil, false, 0
	other := w.after.copy()
	other.put(named("c"))
	long := program.FixedText{Is: strings.Repeat("a", 20_000)}
	w.lines = []program.Step{program.Expect{Holds: program.Compare{Sign: "!=", Left: program.Join{Left: long, Right: long}, Right: long}}}
	r.Room = w.after.size + 60_000
	if err := r.trying(func() { r.passes(w, other, nil) }); !tight(err) {
		t.Errorf("another 50,000 and 40,000 bytes fit into 60,000: %v", err)
	}
}

func TestANameKeepsItsOldValueDuringAReplay(t *testing.T) {
	r := New(silent{})
	r.ctx, r.left = context.Background(), enough
	long := func(letter string) program.FixedText { return program.FixedText{Is: strings.Repeat(letter, 20_000)} }
	r.name(1, strings.Repeat("a", 40_000))
	w, _, _, _ := changed(
		program.Const{Slot: 1, Is: program.Join{Left: long("b"), Right: long("c")}},
		program.Expect{Holds: program.Compare{Sign: "!=", Left: program.Join{Left: long("d"), Right: long("e")}, Right: long("f")}},
	)
	r.store = w.after
	r.Room = r.held + w.after.size + 60_000
	if err := r.trying(func() { r.passes(w, w.after, nil) }); !tight(err) {
		t.Errorf("two more texts of 40,000 fit into 60,000: %v", err)
	}
	if r.held < 40_000 || r.held > 41_000 {
		t.Errorf("the name counts as %d bytes afterwards", r.held)
	}
}

func TestAnotherTextIsMadeOnlyWithRoomForIt(t *testing.T) {
	r := New(silent{})
	r.ctx, r.left, r.Room = context.Background(), enough, 50_000
	long := row{fields: map[string]any{"name": strings.Repeat("a", 5_000_000)}}
	field := program.Field{Name: "name", Kind: program.Text{Low: 0, High: 5_000_000}}
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	err := r.trying(func() { r.other(watch{after: empty()}, long, row{}, field) })
	runtime.ReadMemStats(&after)
	if !tight(err) {
		t.Errorf("5,000,000 bytes fit into 50,000: %v", err)
	}
	if made := after.TotalAlloc - before.TotalAlloc; made > 1_000_000 {
		t.Errorf("%d bytes were made first", made)
	}
}

func TestAReplayWithoutARowStillHoldsIt(t *testing.T) {
	r := New(silent{})
	r.ctx, r.left = context.Background(), enough
	long := program.FixedText{Is: strings.Repeat("a", 20_000)}
	w, now, _, _ := changed(program.Expect{Holds: program.Compare{Sign: "!=", Left: program.Join{Left: long, Right: long}, Right: long}})
	now.of.Fields = append(now.of.Fields, program.Field{Name: "name", Kind: program.Text{Low: 0, High: 60_000}})
	now.fields["name"] = strings.Repeat("b", 50_000)
	w.before, w.after = empty(), empty()
	w.after.put(now)
	r.store = w.after
	r.Room = w.after.size + 30_000
	if err := r.trying(func() { r.added(w, now) }); !tight(err) {
		t.Errorf("40,000 bytes fit into 30,000: %v", err)
	}
}

func TestWhatAgainCouldSendCountsUntilTheNextRequest(t *testing.T) {
	for _, room := range []struct {
		bytes int
		fits  bool
	}{{150_000, false}, {400_000, true}} {
		s := start(t)
		if err := s.run("procedure long(body: text(0 to 60000))\n  who: signedIn\n  fails: \"No.\"\n  return { body }"); err != nil {
			t.Fatal(err)
		}
		half := `"` + strings.Repeat("a", 25_000) + `"`
		// The visitor is sent away before the text gets a name.
		s.runner.Room = s.runner.held + s.runner.store.size + room.bytes
		err := s.run("test \"It stays\"\n  expect visitor asks long(" + half + " + " + half + ") == SignedOut\n  const other = " + half + " + " + half + "\n  const more = other + " + half + "\n  expect other != more")
		if room.fits && err != nil || !room.fits && !tight(err) {
			t.Errorf("with %d bytes: %v", room.bytes, err)
		}
		if s.runner.last.takes != 0 {
			t.Error("it still counts after the test")
		}
	}
}

// The lines of the request before are tried again while the next one is already put together.
func TestWhatTheNextRequestSendsCountsWhileTheOneBeforeIsLookedAt(t *testing.T) {
	for _, room := range []struct {
		bytes int
		fits  bool
	}{{100_000, false}, {1_000_000, true}} {
		s := start(t)
		if err := s.run("table Note\n  title: text(1 to 60000)\n\n  can\n    read: anyone\n    add: anyone"); err != nil {
			t.Fatal(err)
		}
		if err := s.run("procedure short(title: text(1 to 60000))\n  fails: \"No.\"\n  only: adds Note\n  save new Note { title }\n  return Done"); err != nil {
			t.Fatal(err)
		}
		if err := s.run("procedure long(body: text(0 to 60000))\n  who: signedIn\n  fails: \"No.\"\n  return { body }"); err != nil {
			t.Fatal(err)
		}
		half := `"` + strings.Repeat("a", 25_000) + `"`
		s.runner.Room = s.runner.held + s.runner.store.size + room.bytes
		err := s.run("test \"It counts\"\n  expect visitor asks short(\"b\") == Done\n  expect (" + half + " + " + half + ") != \"b\" && count Note where { title: \"b\" } == 1\n  expect visitor asks long(" + half + " + " + half + ") == SignedOut")
		if room.fits && err != nil || !room.fits && !tight(err) {
			t.Errorf("with %d bytes: %v", room.bytes, err)
		}
	}
}

func TestTheLimitGoesByTheClock(t *testing.T) {
	s := booked(t)
	s.runner.tools = &heard{}
	often := `Refused "Too often. Try again later."`
	s.says("mia asks takeSeats(booking.id, 5)", `Refused "There aren't that many seats."`)
	s.says("mia asks takeSeats(booking.id, 1)", "Done")
	s.runner.now += 3_000_000
	s.says("mia asks takeSeats(booking.id, 2)", "Done")
	s.says("mia asks takeSeats(booking.id, 3)", often)
	s.says("ana asks takeSeats(booking.id, 3)", "NotFound")
	s.runner.now += 599_999
	s.says("mia asks takeSeats(booking.id, 3)", often)
	// The first one is an hour ago now, and the second one isn't.
	s.runner.now++
	s.says("mia asks takeSeats(booking.id, 3)", "Done")
	s.says("mia asks takeSeats(booking.id, 4)", often)
	if err := s.runner.Run(context.Background(), nil); err != nil {
		t.Fatal(err)
	}
}

func TestTheLimitIsCountedOnceMoreWithTheWrite(t *testing.T) {
	s := booked(t)
	s.runner.tools = &heard{}
	s.says("mia asks takeSeats(booking.id, 1)", "Done")
	s.runner.between = func() { s.runner.store.counted = append(s.runner.store.counted, s.runner.store.counted[0]) }
	s.says("mia asks takeSeats(booking.id, 2)", `Refused "Too often. Try again later."`)
	s.runner.between = nil
	s.says("read Booking where { id: booking.id } pick { taken }", "{ taken: 1 }")
}
