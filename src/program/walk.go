package program

import "reflect"

// Walk goes through a part of a program and all it names, such as the procedures that a test asks. see gets each value, step and the like, and each pointer once, and says whether it goes further in there.
func Walk(from any, see func(any) bool) {
	seen := map[any]bool{}
	var walk func(at reflect.Value)
	walk = func(at reflect.Value) {
		switch at.Kind() {
		case reflect.Interface:
			walk(at.Elem())
		case reflect.Pointer:
			if at.IsNil() || seen[at.Interface()] {
				return
			}
			seen[at.Interface()] = true
			if see(at.Interface()) {
				walk(at.Elem())
			}
		case reflect.Slice:
			for i := range at.Len() {
				walk(at.Index(i))
			}
		case reflect.Struct:
			if !see(at.Interface()) {
				return
			}
			for i := range at.NumField() {
				walk(at.Field(i))
			}
		}
	}
	walk(reflect.ValueOf(from))
}
