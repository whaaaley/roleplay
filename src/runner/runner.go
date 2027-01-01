// Package runner does what a checked program says, step by step, on this computer.
package runner

import (
	"context"
	"fmt"
	"maps"
	"runtime"
	"strconv"
	"unicode/utf8"

	"github.com/whaaaley/roleplay/src/needed"
	"github.com/whaaaley/roleplay/src/program"
)

// Tools is all that a program can reach outside of itself.
type Tools interface {
	Print(text string) error
}

// Runner keeps the values of names, so that a REPL can hand it one entry after the other.
type Runner struct {
	tools  Tools
	values map[program.Slot]any
	// sizes says how much memory each of these takes, and held what they take together.
	sizes map[program.Slot]int
	held  int
	// born are the names that the entry under way has made.
	born map[program.Slot]bool
	// pending is what the values take that the step under way has made, until it is over or they have a name.
	pending int
	// kept is what the plan, the reads and the watched request hold on to.
	kept  int
	store *store
	// ctx ends when somebody stops the run.
	ctx context.Context
	// by is who asks, and after where the list goes on that the procedure gives. fails are the checks that don't pass.
	by    asker
	after any
	fails map[failing]bool
	// now is the time, which stands still.
	now moment
	// asked is the procedure that runs, and back what it gave.
	asked *program.Procedure
	back  any
	// last is the last request, number how many there were, and began the rows as they were when it began.
	last   request
	number int
	began  *store
	// reads are what the request has read so far, and plan what it wants to write. planning says that more comes.
	reads    []seen
	plan     []write
	planning bool
	// watching says that a test runs, watch is its last request, and heard what the line under way has been answered. replay gives those answers once more.
	watching bool
	watch    *watch
	heard    []any
	asks     int
	replay   *replay
	// unseen are the fields of new rows that no expect of the test looks at.
	unseen []string
	// between runs before each write goes through, so that a test can change something there.
	between func()
	// tested says of which requests the test under way has held the answer against something, and 0 stands for a function.
	tested map[int]bool
	// seen is where it notes which rights were asked for, or nil.
	seen *needed.Seen
	// hunt is there while a test about every case runs.
	hunt *hunt
	// brief says that nobody reads how it failed.
	brief bool
	// hints are those of the only test that runs here, or nil.
	hints *Hints
	// Most is how much work one entry may take, and left what remains of it. loop is the line of the loop that runs.
	Most, left, loop int
	// Room is how many bytes all names and rows take at most, about.
	Room int
	// depth is how many calls stand inside each other.
	depth int
}

// enough is about a second of work.
const enough = 10_000_000

func New(tools Tools) *Runner {
	return &Runner{tools: tools, values: map[program.Slot]any{}, sizes: map[program.Slot]int{}, store: empty(), born: map[program.Slot]bool{}, tested: map[int]bool{}, fails: map[failing]bool{}, now: clock, Most: enough, Room: fullest}
}

// span is a list of numbers that is never written out, since it can be longer than the memory.
type span struct{ from, to int64 }

// Failed says that a program did something that can't go on, such as an expect that isn't true.
type Failed struct {
	Says string
	// Case shows what went wrong in a test about every case, or is nil.
	Case *Case
	// limit says that there was too much work or too little memory, so that nothing is known about the program.
	limit bool
}

// Cut says that the work or the memory ran out, so that nothing is known about the program.
func (f Failed) Cut() bool { return f.limit }

func (f Failed) Error() string { return f.Says }

func stop(says string, with ...any) { panic(Failed{Says: fmt.Sprintf(says, with...)}) }

// full stops a program that needs more than there is.
func full(says string, with ...any) { panic(Failed{Says: fmt.Sprintf(says, with...), limit: true}) }

// Run does the steps of one entry. It stops when the context ends, a tool fails or the work gets too much.
func (r *Runner) Run(ctx context.Context, steps []program.Step) error {
	r.ctx, r.left, r.loop, r.back, r.depth, r.pending, r.kept = ctx, r.Most, 0, nil, 0, 0, 0
	clear(r.born)
	err := r.try(steps)
	if err != nil {
		// What stopped halfway hasn't put its names away, and no later line can reach them.
		for slot := range r.born {
			delete(r.values, slot)
			delete(r.sizes, slot)
		}
		r.count()
	}
	return err
}

// Aimed makes the cases of the only test it runs from these hints. With nil they come from the program as it is now.
func (r *Runner) Aimed(hints *Hints) *Runner {
	r.hints = hints
	return r
}

// Briefly leaves out what is only there to be read, such as a smaller case of the same mistake. most is how much work it may take.
func (r *Runner) Briefly(most int) *Runner {
	r.brief, r.Most = true, min(r.Most, most)
	return r
}

// Worked says how much work the last entry took.
func (r *Runner) Worked() int { return r.Most - r.left }

// Keep lets go of every value and row that no later line can reach.
func (r *Runner) Keep(slots map[program.Slot]bool, tables map[*program.Table]bool) {
	maps.DeleteFunc(r.values, func(slot program.Slot, _ any) bool { return !slots[slot] })
	maps.DeleteFunc(r.sizes, func(slot program.Slot, _ int) bool { return !slots[slot] })
	r.count()
	for at, one := range r.store.rows {
		if !tables[at.of] {
			r.store.drop(one)
		}
	}
	maps.DeleteFunc(r.store.last, func(table *program.Table, _ int64) bool { return !tables[table] })
}

// count adds up anew what the names take.
func (r *Runner) count() {
	r.held = 0
	for _, size := range r.sizes {
		r.held += size
	}
}

// try turns what ended the steps early into an error.
func (r *Runner) try(steps []program.Step) error {
	return r.trying(func() { r.steps(steps) })
}

func (r *Runner) trying(run func()) (err error) {
	defer func() {
		caught := recover()
		if caught == nil {
			return
		}
		failed, ours := caught.(error)
		if !ours {
			panic(caught)
		}
		if _, broken := caught.(runtime.Error); broken {
			panic(caught)
		}
		err = failed
	}()
	run()
	return nil
}

// spend counts work, so that every entry comes to an end.
func (r *Runner) spend(work int) {
	r.left -= work
	if r.left >= 0 {
		return
	}
	if r.loop > 0 {
		full("line %d goes on for too long, so it was stopped", r.loop)
	}
	full("this goes on for too long, so it was stopped")
}

// steps does one after the other, until one of them returns.
func (r *Runner) steps(steps []program.Step) {
	for _, step := range steps {
		if err := r.ctx.Err(); err != nil {
			panic(err)
		}
		r.spend(1)
		before := r.pending
		if r.hunt != nil && r.depth == 0 && r.asked == nil {
			r.hunts(step)
		} else {
			r.step(step)
		}
		r.pending = before
		if r.back != nil {
			return
		}
	}
}

func (r *Runner) step(step program.Step) {
	switch step := step.(type) {
	case program.Const:
		before := r.pending
		value := r.value(step.Is)
		// From here on it counts with its name.
		r.pending = before
		r.name(step.Slot, value)
	case program.Print:
		r.print(r.shown(r.value(step.Of)))
	case program.Several:
		r.steps(step.Steps)
	case program.Given:
		r.fails[failing{step.Check, r.person(step.Who)}] = true
	case program.Clock:
		r.now = moment(step.At)
	case program.If:
		if step.Must {
			r.expect(program.Expect{Holds: step.Holds, Line: step.Line})
			r.steps(step.Steps)
			break
		}
		if r.value(step.Holds).(bool) {
			r.steps(step.Steps)
		}
	case program.Return:
		if find, ours := step.Is.(program.Find); ours && find.Paged {
			r.back = r.listing(find)
			break
		}
		r.back = r.value(step.Is)
		if is, ours := r.back.(outcome); ours && is.is == "Refused" && r.seen != nil {
			r.seen.Ended[needed.Ending{Procedure: r.asked, At: step.At}] = true
		}
	case program.Save:
		r.save(step)
	case program.Together:
		r.together(step.Steps)
	case program.Delete:
		r.delete(step)
	case program.Expect:
		r.expect(step)
	case program.Someone:
		r.someone(step)
	case program.Test:
		r.test(step)
	case program.For:
		r.over(step)
	}
}

// name gives a name its value, as long as there is memory for it.
func (r *Runner) name(slot program.Slot, value any) {
	takes, before := size(value), r.sizes[slot]
	if r.replay != nil && !r.replay.renamed[slot] {
		before, r.replay.renamed[slot] = 0, true
	}
	r.spend(takes / 100)
	r.room(takes - before)
	r.held += takes - before
	if _, there := r.sizes[slot]; !there {
		r.born[slot] = true
	}
	r.values[slot], r.sizes[slot] = value, takes
}

const fullest = 100_000_000

// copies makes sure that there is room for so many new bytes, before anything is copied.
func (r *Runner) copies(bytes int) {
	r.spend(bytes / 10)
	r.room(bytes)
	r.pending += bytes
}

// clone copies the store once there is room for it. It counts until the step under way is over.
func (r *Runner) clone(s *store) *store {
	bytes := s.copies()
	r.room(bytes)
	r.pending += bytes
	return s.copy()
}

// room stops the program when so much more doesn't fit in.
func (r *Runner) room(more int) {
	if !r.hasRoom(more) {
		full("the names and rows here take %d MB, and more doesn't fit in", r.Room/1_000_000)
	}
}

// hasRoom says whether there is room for so many bytes more.
func (r *Runner) hasRoom(more int) bool {
	return r.held+r.pending+r.kept+r.last.takes+r.store.size+r.store.records()+more <= r.Room
}

// shown writes a value, once it is clear that this isn't too much.
func (r *Runner) shown(value any) string {
	r.spend(size(value) / 10)
	return shown(value)
}

func (r *Runner) compare(sign string, a, b any) bool {
	r.spend((size(a) + size(b)) / 100)
	return compare(sign, a, b)
}

func (r *Runner) print(text string) {
	r.spend(len(text)/10 + 10)
	if err := r.tools.Print(text); err != nil {
		panic(err)
	}
}

func (r *Runner) over(step program.For) {
	outside := r.loop
	// again does the lines for one value, and says whether the loop goes on.
	again := func(value any) bool {
		r.loop = step.Line
		r.spend(1)
		r.name(step.Slot, value)
		r.steps(step.Steps)
		return r.back == nil
	}
	r.goes(r.value(step.In), again)
	r.loop = outside
}

func shown(value any) string {
	switch value := value.(type) {
	case int64:
		return strconv.FormatInt(value, 10)
	case span:
		return fmt.Sprintf("%d to %d", value.from, value.to)
	}
	return more(value)
}

func (r *Runner) value(value program.Value) any {
	r.spend(1)
	before := r.pending
	made := r.once(value)
	switch made.(type) {
	case int64, bool:
		// Nothing is left of what it was worked out from.
		r.pending = before
	}
	return made
}

func (r *Runner) once(value program.Value) any {
	switch value := value.(type) {
	case program.FixedNumber:
		return value.Is
	case program.FixedText:
		return value.Is
	case program.Named:
		return r.values[value.Slot]
	case program.Join:
		before := r.pending
		left, right := r.value(value.Left).(string), r.value(value.Right).(string)
		if left == "" || right == "" {
			// Go gives the other one as it is.
			return left + right
		}
		r.copies(len(left) + len(right))
		r.pending = before + len(left) + len(right)
		return left + right
	case program.AsText:
		number := r.value(value.Of).(int64)
		r.copies(digits(number))
		return shown(number)
	case program.Range:
		return span{r.value(value.From).(int64), r.value(value.To).(int64)}
	case program.Call:
		return r.call(value)
	case program.Length:
		of := r.value(value.Of)
		text, ours := of.(string)
		if !ours {
			return int64(r.long(of))
		}
		r.spend(len(text) / 100)
		return int64(utf8.RuneCountInString(text))
	case program.Start:
		before := r.pending
		text, count := r.value(value.Of).(string), r.value(value.Count).(int64)
		first := r.start(text, count)
		if len(first) < len(text) {
			// The whole text isn't needed any more.
			r.pending = before + len(first)
		}
		return first
	case program.FixedBoolean:
		return value.Is
	case program.FixedChoice:
		return choice{value.Of, value.Is}
	case program.FixedNothing:
		return nothing{}
	case program.Again:
		before := r.pending
		gave := r.watched(r.again)
		r.pending = before + size(gave)
		return gave
	case program.Already:
		if value.Rows == nil {
			return already{any: true}
		}
		made := already{}
		for _, one := range r.each(value.Rows) {
			made.added = append(made.added, one.(key))
		}
		return made
	case program.FixedOutcome:
		return outcome{value.Is, value.Says}
	case program.Me:
		return r.by.me
	case program.Now:
		return r.now
	case program.NewSecret:
		r.store.drawn++
		return r.store.drawn
	case program.FieldOf:
		return field(r.value(value.Of), value.Name)
	case program.Compare:
		return r.compare(value.Sign, r.value(value.Left), r.value(value.Right))
	case program.Both:
		return r.value(value.Left).(bool) && r.value(value.Right).(bool)
	case program.Either:
		return r.value(value.Left).(bool) || r.value(value.Right).(bool)
	case program.Not:
		return !r.value(value.Of).(bool)
	case program.New:
		return r.fresh(value)
	case program.With:
		return r.with(value)
	case program.Pick:
		of := r.value(value.Of)
		switch of.(type) {
		case row, record:
			return pick(of, value.Fields)
		}
		return r.picks(of, value.Fields)
	case program.Items:
		items := r.places(len(value.Is))
		for _, one := range value.Is {
			items = append(items, plain(r.value(one)))
		}
		return r.listed(items)
	case program.Chain:
		return r.chain(r.items(value.Left), r.items(value.Right))
	case program.Over:
		return r.worksOut(value, r.value)
	case program.First:
		return r.first(r.value(value.Of))
	case program.Rest:
		of := r.value(value.Of)
		return r.some(of, 1, r.long(of))
	case program.Cut:
		of, count := r.value(value.Of), r.value(value.Count).(int64)
		return r.some(of, 0, int(min(int64(r.long(of)), count)))
	case program.Where:
		return r.where(value)
	case program.Plays:
		return r.plays(value)
	case program.In:
		item := plain(r.value(value.Item))
		return r.in(item, r.value(value.List))
	case program.Fields:
		made := record{fields: r.pairs(value.Pairs)}
		for _, pair := range value.Pairs {
			made.names = append(made.names, pair.Name)
		}
		return made
	case program.Find:
		return r.find(value, nil)
	case program.Ask:
		who, before := r.person(value.Who), r.pending
		given := r.each(value.Given)
		var after any
		if value.After != nil {
			after = r.value(value.After)
		}
		gave := r.watched(func() any {
			// Until here they lived on in this step. From now on the request counts them.
			r.pending = before
			return r.ask(who, value.Procedure, given, after)
		})
		// It was made in a step that is over, and still lives on here.
		r.pending = before + size(gave)
		return gave
	case program.Math:
		return math(value.Sign, r.value(value.Left).(int64), r.value(value.Right).(int64))
	}
	panic(fmt.Sprintf("the runner doesn't know %T", value))
}

// digits says how many letters a number takes, with its minus.
func digits(number int64) int {
	long := 1
	if number < 0 {
		long++
	}
	for number /= 10; number != 0; number /= 10 {
		long++
	}
	return long
}

// math never overflows and never divides by zero, since the checker has worked out the limits.
func math(sign byte, a, b int64) int64 {
	switch sign {
	case '+':
		return a + b
	case '-':
		return a - b
	case '*':
		return a * b
	case '/':
		return a / b
	}
	return a % b
}
