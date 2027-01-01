package runner

import "github.com/whaaaley/roleplay/src/program"

// weigh works out a condition. tests says that what a function gives, held against something else, has decided it. In
// one such as f(1) == 2 || 1 == 1 it is the right side that decides, so nothing is tested there.
func (r *Runner) weigh(value program.Value) (is bool, tests []int) {
	r.spend(1)
	switch value := value.(type) {
	case program.Compare:
		left, right, tests := r.both(value)
		return r.compare(value.Sign, left, right), tests
	case program.In:
		if value.Weighs {
			is, tests = r.weigh(value.Item)
			all := r.value(value.List)
			// In a list with both, or with neither, the condition decides nothing.
			if r.in(is, all) == r.in(!is, all) {
				return r.in(is, all), nil
			}
			return r.in(is, all), tests
		}
		item, all := plain(r.value(value.Item)), r.value(value.List)
		if r.long(all) == 0 {
			return false, nil
		}
		return r.in(item, all), value.Tests
	case program.Plays:
		return r.plays(value), value.Tests
	case program.Not:
		is, tests = r.weigh(value.Of)
		return !is, tests
	case program.Both:
		return r.sides(value.Left, value.Right, false)
	case program.Either:
		return r.sides(value.Left, value.Right, true)
	case program.Over:
		// Where it holds, each item has decided it, and where it doesn't, the last one alone.
		var one, some []int
		is = r.worksOut(value, func(value program.Value) any {
			var holds bool
			holds, one = r.weigh(value)
			some = append(some, one...)
			return holds
		}).(bool)
		if is {
			return is, some
		}
		return is, one
	}
	return r.value(value).(bool), nil
}

// sides weighs || and &&, where the left side alone decides when it is this.
func (r *Runner) sides(left, right program.Value, alone bool) (is bool, tests []int) {
	is, tests = r.weigh(left)
	if is == alone {
		return is, tests
	}
	is, other := r.weigh(right)
	// Where both had to be the same, both have decided it.
	if is == alone {
		return is, other
	}
	return is, append(other, tests...)
}

// both works out the two sides of a comparison.
func (r *Runner) both(value program.Compare) (left, right any, tests []int) {
	if value.Weighs == program.LeftSide {
		left, tests = r.weigh(value.Left)
		return left, r.value(value.Right), tests
	}
	left = r.value(value.Left)
	if value.Weighs == program.RightSide {
		right, tests = r.weigh(value.Right)
		return left, right, tests
	}
	return left, r.value(value.Right), value.Tests
}
