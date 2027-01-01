package packed

import "slices"

// A node is one part of a calculation. The file has it twice: as it is, for Lean, and as the steps it comes to, for the engine. There are few kinds of them, so that Lean needs few cases, and docs/file.md has the same list.
type node interface {
	// words writes it down for Lean.
	words() []uint32
	// steps writes what the engine does, with the value on the stack afterwards.
	steps(w *work)
}

const (
	treeFixed = iota
	treeText
	treeName
	treeOne
	treeTwo
	treePart
	treeCall
	treeList
	treeLet
	treeEach
	treeSum
	treeAny
	treeBoth
)

type (
	fixed int64
	text  string
	// name is the place of a name.
	name uint32
	// one and two work something out of one or two values. how is the step that does it.
	one struct {
		how uint32
		of  node
	}
	two struct {
		how         uint32
		left, right node
	}
	// join puts two texts or two lists one behind the other, and wide is how many numbers an item takes.
	join struct {
		wide        uint32
		left, right node
	}
	// both is &&, and the right one is worked out only where the left one is true.
	both struct{ left, right node }
	part struct {
		at uint32
		of node
	}
	// call names a function by its place among the functions.
	call struct {
		function uint32
		given    []node
	}
	list []node
	// let gives a place a value, for what stands behind it.
	let struct {
		at       uint32
		is, then node
	}
	// kept goes through a list. left holds what is left of it, item the one it is at, and count how many were kept. An item is kept when all of only hold, and is says what becomes of it.
	kept struct {
		left, item, count uint32
		of                node
		only              []node
		is                node
	}
	sum struct {
		left, item uint32
		of, is     node
	}
	// some asks whether something holds for one item at least.
	some struct {
		left, item uint32
		of, is     node
	}
)

func nodes(all []node) []uint32 { return many(all, node.words) }

func (n fixed) words() []uint32 { return slices.Concat([]uint32{treeFixed}, wide(int64(n))) }
func (n text) words() []uint32  { return slices.Concat([]uint32{treeText}, word(string(n))) }
func (n name) words() []uint32  { return []uint32{treeName, uint32(n)} }
func (n one) words() []uint32   { return slices.Concat([]uint32{treeOne, n.how}, n.of.words()) }
func (n two) words() []uint32 {
	return slices.Concat([]uint32{treeTwo, n.how}, n.left.words(), n.right.words())
}

// words has workJoin for two texts, and the number behind it for two lists.
func (n join) words() []uint32 {
	return slices.Concat([]uint32{treeTwo, workJoin + n.wide - letter}, n.left.words(), n.right.words())
}
func (n both) words() []uint32 {
	return slices.Concat([]uint32{treeBoth}, n.left.words(), n.right.words())
}
func (n part) words() []uint32 { return slices.Concat([]uint32{treePart, n.at}, n.of.words()) }
func (n call) words() []uint32 {
	return slices.Concat([]uint32{treeCall, n.function}, nodes(n.given))
}
func (n list) words() []uint32 { return slices.Concat([]uint32{treeList}, nodes(n)) }
func (n let) words() []uint32 {
	return slices.Concat([]uint32{treeLet, n.at}, n.is.words(), n.then.words())
}
func (n kept) words() []uint32 {
	return slices.Concat([]uint32{treeEach, n.left, n.item, n.count}, n.of.words(), nodes(n.only), n.is.words())
}
func (n sum) words() []uint32 {
	return slices.Concat([]uint32{treeSum, n.left, n.item}, n.of.words(), n.is.words())
}
func (n some) words() []uint32 {
	return slices.Concat([]uint32{treeAny, n.left, n.item}, n.of.words(), n.is.words())
}

func (n fixed) steps(w *work) { w.fixed(int64(n)) }
func (n text) steps(w *work)  { w.put(workText); w.put(word(string(n))...) }
func (n name) steps(w *work)  { w.put(workName, uint32(n)) }
func (n one) steps(w *work)   { n.of.steps(w); w.put(n.how) }
func (n two) steps(w *work)   { n.left.steps(w); n.right.steps(w); w.put(n.how) }
func (n join) steps(w *work)  { n.left.steps(w); n.right.steps(w); w.put(workJoin, n.wide) }
func (n part) steps(w *work)  { n.of.steps(w); w.put(workItem, n.at) }

// steps goes on past the right one when the left one is false, to a false that stands behind it.
func (n both) steps(w *work) {
	n.left.steps(w)
	not := w.jump(workUnless)
	n.right.steps(w)
	done := w.jump(workJump)
	w.here(not)
	w.fixed(0)
	w.here(done)
}

func (n call) steps(w *work) {
	for _, given := range n.given {
		given.steps(w)
	}
	w.put(workCall, 0)
	w.calls[len(w.code)-1] = n.function
}

func (n list) steps(w *work) {
	for _, item := range n {
		item.steps(w)
	}
	w.fixed(int64(len(n)))
	w.put(workList)
}

func (n let) steps(w *work) {
	n.is.steps(w)
	w.put(workSet, n.at)
	n.then.steps(w)
}

// loops goes through the list at a place, and does gets where the next item begins.
func (w *work) loops(left, item uint32, does func(next int)) {
	next := len(w.code)
	w.put(workName, left, workLong)
	end := w.jump(workUnless)
	w.put(workName, left, workItem, 0, workSet, item, workName, left, workRest, workSet, left)
	does(next)
	w.here(end)
}

func (n kept) steps(w *work) {
	n.of.steps(w)
	w.put(workSet, n.left)
	w.fixed(0)
	w.put(workSet, n.count)
	w.loops(n.left, n.item, func(next int) {
		for _, only := range n.only {
			only.steps(w)
			w.back(workUnless, next)
		}
		n.is.steps(w)
		w.put(workName, n.count)
		w.fixed(1)
		w.put(workAdd, workSet, n.count)
		w.back(workJump, next)
	})
	w.put(workName, n.count, workList)
}

func (n sum) steps(w *work) {
	n.of.steps(w)
	w.put(workSet, n.left)
	w.fixed(0)
	w.loops(n.left, n.item, func(next int) {
		n.is.steps(w)
		w.put(workAdd)
		w.back(workJump, next)
	})
}

func (n some) steps(w *work) {
	n.of.steps(w)
	w.put(workSet, n.left)
	var done int
	w.loops(n.left, n.item, func(next int) {
		n.is.steps(w)
		w.back(workUnless, next)
		w.fixed(1)
		done = w.jump(workJump)
	})
	w.fixed(0)
	w.here(done)
}

// A line is one line of a function: a name that gets a value, an if, or a return.
type line interface {
	words() []uint32
	steps(w *work)
}

const (
	treeConst = iota
	treeIf
	treeReturn
)

type (
	sets struct {
		at uint32
		is node
	}
	ifs struct {
		holds node
		lines []line
	}
	gives struct{ is node }
)

func (l sets) words() []uint32 { return slices.Concat([]uint32{treeConst, l.at}, l.is.words()) }
func (l ifs) words() []uint32 {
	return slices.Concat([]uint32{treeIf}, l.holds.words(), many(l.lines, line.words))
}
func (l gives) words() []uint32 { return slices.Concat([]uint32{treeReturn}, l.is.words()) }

func (l sets) steps(w *work) {
	l.is.steps(w)
	w.put(workSet, l.at)
}

func (l ifs) steps(w *work) {
	l.holds.steps(w)
	past := w.jump(workUnless)
	for _, line := range l.lines {
		line.steps(w)
	}
	w.here(past)
}

func (l gives) steps(w *work) {
	l.is.steps(w)
	w.put(workBack, w.names)
}
