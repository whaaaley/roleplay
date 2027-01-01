package runner

import (
	"fmt"
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// more writes the values that have to do with tables, as they would stand in a program.
func more(value any) string {
	switch value := value.(type) {
	case string:
		return value
	case bool:
		return fmt.Sprint(value)
	case nothing:
		return "Nothing"
	case key:
		return fmt.Sprintf("%s %d", value.of.Name, value.n)
	case outcome:
		if value.says != "" {
			return value.is + ` "` + value.says + `"`
		}
		return value.is
	case already:
		if value.any {
			return "AlreadyDone"
		}
		items := make([]string, len(value.added))
		for i, one := range value.added {
			items[i] = shown(one)
		}
		return "AlreadyDone [" + strings.Join(items, ", ") + "]"
	case choice:
		return value.of.Name + "." + value.is
	case moment:
		return value.String()
	case secret:
		return fmt.Sprintf("secret %d", value)
	case place:
		return "behind " + shown(value.behind)
	case row:
		if value.pick != nil {
			picked := pick(value, value.pick)
			return braces(picked.names, picked.fields)
		}
		return shown(value.key) + " " + braces(value.of.Names(), value.fields)
	case record:
		return braces(value.names, value.fields)
	case rows:
		if len(value) == 0 {
			return "no rows"
		}
		return lines(value)
	case list:
		if len(value.items) > 0 {
			if _, sets := value.items[0].(record); sets {
				return lines(value.items)
			}
		}
		return inside(value)
	}
	panic(fmt.Sprintf("the runner can't show %T", value))
}

// size says about how many bytes a value takes.
func size(value any) int {
	const each = 100
	switch value := value.(type) {
	case string:
		return each + len(value)
	case row:
		takes := each
		for name, one := range value.fields {
			// How long a field is that wasn't asked for would show in how much work a procedure takes. The store counts it anyway.
			if value.bound && !slices.Contains(value.named, name) && !slices.ContainsFunc(value.pick, func(one program.Picked) bool { return one.Name == name }) {
				one = nil
			}
			takes += size(one)
		}
		for _, one := range value.opened {
			takes += size(one)
		}
		if value.before != nil {
			takes += size(*value.before)
		}
		return takes
	case record:
		takes := each
		for _, one := range value.fields {
			takes += size(one)
		}
		return takes
	case rows:
		takes := 0
		for _, one := range value {
			takes += size(one)
		}
		return takes
	case list:
		return value.takes
	}
	return each
}

func lines[T any](list []T) string {
	var shows []string
	for _, one := range list {
		shows = append(shows, shown(one))
	}
	return strings.Join(shows, "\n")
}

// inside writes a value that stands in another one.
func inside(value any) string {
	switch value := value.(type) {
	case string:
		return `"` + value + `"`
	case list:
		var parts []string
		for _, one := range value.items {
			parts = append(parts, inside(one))
		}
		return "[" + strings.Join(parts, ", ") + "]"
	case rows:
		var parts []string
		for _, one := range value {
			parts = append(parts, shown(one))
		}
		return "[" + strings.Join(parts, ", ") + "]"
	}
	return shown(value)
}

func braces(names []string, fields map[string]any) string {
	var parts []string
	for _, name := range names {
		parts = append(parts, name+": "+inside(fields[name]))
	}
	return "{ " + strings.Join(parts, ", ") + " }"
}

func field(of any, name string) any {
	switch of := of.(type) {
	case row:
		if inside, ours := of.opened[name]; ours {
			return inside
		}
		return of.field(name)
	case record:
		return of.fields[name]
	case already:
		stop("the answer is AlreadyDone, so it has no %s", name)
	case outcome:
		stop("the answer is %s, so it has no %s", shown(of), name)
	}
	panic(fmt.Sprintf("%T has no fields", of))
}

func compare(sign string, a, b any) bool {
	switch sign {
	case "==":
		return same(a, b)
	case "!=":
		return !same(a, b)
	case "<":
		return ordered(a) < ordered(b)
	case "<=":
		return ordered(a) <= ordered(b)
	case ">":
		return ordered(a) > ordered(b)
	}
	return ordered(a) >= ordered(b)
}
