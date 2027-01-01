;; The engine. It runs every program of the words in piece 9, and the program is data in its memory, as docs/file.md lays it out.
;; It has no import and no global, and no instruction here writes to the memory: it can reach nothing, and it keeps nothing between two calls.
;; The tools hand in facts as the bits of one number. Which bit says what stands with the table in the file.
(module
  (memory (export "memory") 1)

  ;; Before anything is read: 1 to go on, 0 when nobody is signed in.
  (func (export "begin") (param $me i64) (result i32)
    (i64.ne (local.get $me) (i64.const 0)))

  ;; After the `read`. `at` is where the code of the procedure begins, `there` says whether the row is.
  ;; Gives what to do, and where in the file it stands: 0 NotFound, 1 Refused, 2 save these fields and then answer, 3 answer.
  (func (export "found") (param $at i32) (param $there i32) (param $facts i32) (result i32 i32)
    (local $left i32) (local $list i32)
    ;; For each field behind `pick`, one of its rights has to be among the facts. If not, it is as if no row were there.
    (local.set $left (i32.load (local.get $at)))
    (local.set $at (i32.add (local.get $at) (i32.const 4)))
    (loop $picks
      (if (local.get $left)
        (then
          (if (i32.eqz (i32.and (i32.load (local.get $at)) (local.get $facts)))
            (then (local.set $there (i32.const 0))))
          (local.set $at (i32.add (local.get $at) (i32.const 4)))
          (local.set $left (i32.sub (local.get $left) (i32.const 1)))
          (br $picks))))
    ;; Step 1 is `if (found == Nothing) return NotFound`. Each other one ends here.
    (loop $steps
      (if (i32.eq (i32.load (local.get $at)) (i32.const 1))
        (then
          (if (i32.eqz (local.get $there)) (then (return (i32.const 0) (i32.const 0))))
          (local.set $at (i32.add (local.get $at) (i32.const 4)))
          (br $steps))))
    (if (i32.eqz (i32.load (local.get $at))) (then (return (i32.const 0) (i32.const 0))))
    (if (i32.eq (i32.load (local.get $at)) (i32.const 3))
      (then (return (i32.const 3) (i32.add (local.get $at) (i32.const 4)))))
    ;; A save: for each field it sets, one of the rights to edit it has to be among the facts.
    (local.set $list (i32.add (local.get $at) (i32.const 4)))
    (local.set $left (i32.load (local.get $list)))
    (local.set $at (i32.add (local.get $at) (i32.const 8)))
    (loop $sets
      (if (local.get $left)
        (then
          (if (i32.eqz (i32.and (i32.load (local.get $at)) (local.get $facts)))
            (then (return (i32.const 1) (i32.const 0))))
          (local.set $at (i32.add (local.get $at) (i32.const 12)))
          (local.set $left (i32.sub (local.get $left) (i32.const 1)))
          (br $sets))))
    (i32.const 2) (local.get $list))

  ;; After the `save`. The outcome is 0 when it is stored, 1 when something it rested on had changed and nothing was written, and else nobody can tell.
  ;; Gives 0 to answer, 1 to start again, 2 when it failed, 3 when it is not known.
  (func (export "saved") (param $outcome i32) (param $tries i32) (result i32)
    (if (i32.eqz (local.get $outcome)) (then (return (i32.const 0))))
    (if (i32.and (i32.eq (local.get $outcome) (i32.const 1)) (i32.lt_u (local.get $tries) (i32.const 3)))
      (then (return (i32.const 1))))
    (if (i32.eq (local.get $outcome) (i32.const 1)) (then (return (i32.const 2))))
    (i32.const 3)))
