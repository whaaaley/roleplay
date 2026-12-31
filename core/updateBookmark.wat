;; What a compiler would make of `updateBookmark` in docs/teams.md, written by hand for the trial.
;; It has no import, no memory and no global: it can reach nothing, and it keeps nothing between two calls.
;; There is one function for each place where the procedure goes on after it asked for something.
;;
;; A person or a row is a number from 1 on, and 0 is Nothing. A text is a number the hooks gave it, since nothing here looks inside one.
(module
  ;; After the `read`. Gives what to do, and with it the row to save, its new title and the url for the answer:
  ;; 0 NotFound, 1 Refused, 2 save the title of this row.
  (func (export "found")
    (param $me i64) (param $id i64) (param $newTitle i32)
    (param $there i32) (param $owner i64) (param $teamOwner i64) (param $role i32) (param $url i32)
    (result i32 i64 i32 i32)
    ;; Nobody signed in, or no such row.
    (if (i32.or (i64.eqz (local.get $me)) (i32.eqz (local.get $there)))
      (then (return (i32.const 0) (i64.const 0) (i32.const 0) (i32.const 0))))
    ;; edit(title): owner, editor(team). Role 2 is an editor.
    (if (i32.or (i64.eq (local.get $owner) (local.get $me)) (i32.eq (local.get $role) (i32.const 2)))
      (then (return (i32.const 2) (local.get $id) (local.get $newTitle) (local.get $url))))
    ;; read: owner, team.owner, reader(team), editor(team). Role 1 is a reader.
    (if (i32.or (i64.eq (local.get $teamOwner) (local.get $me)) (i32.eq (local.get $role) (i32.const 1)))
      (then (return (i32.const 1) (i64.const 0) (i32.const 0) (i32.const 0))))
    (i32.const 0) (i64.const 0) (i32.const 0) (i32.const 0))

  ;; After the `save`. The outcome is 0 when it is stored, 1 when something it rested on had changed and nothing was written, and else nobody can tell.
  ;; Gives 0 to answer, 1 to start again, 2 when it failed, 3 when it is not known.
  (func (export "saved") (param $outcome i32) (param $tries i32) (result i32)
    (if (i32.eqz (local.get $outcome)) (then (return (i32.const 0))))
    (if (i32.and (i32.eq (local.get $outcome) (i32.const 1)) (i32.lt_u (local.get $tries) (i32.const 3)))
      (then (return (i32.const 1))))
    (if (i32.eq (local.get $outcome) (i32.const 1)) (then (return (i32.const 2))))
    (i32.const 3)))
