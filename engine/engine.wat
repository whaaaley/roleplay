;; The engine. It runs every program of the words in pieces 9 and 12, and the program is data in its memory, as docs/file.md lays it out.
;; It has no import and no global: it can reach nothing. Only `work` writes to the memory, and only between the `top` and the `heap` it is given.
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
    (i32.const 3))

  ;; Works out a function or a procedure that touches no table. `at` is where its code begins. What goes in stands from `frame` on, 8 bytes each.
  ;; The stack goes up from there, and what gets made goes down from `heap`. `left` is how many steps it may take.
  ;; Gives 1 and the value, or 0 when there was no room or no time left. A text or a list is one number: how many in the upper half, and where in the lower one.
  (func (export "work") (param $at i32) (param $frame i32) (param $heap i32) (param $left i32) (result i32 i64)
    (local $top i32) (local $op i32) (local $n i32) (local $from i32) (local $to i32) (local $a i64) (local $b i64)
    ;; The first number of a code says how many names it has. Behind them stands where to go back to, and 0 means out of here.
    (local.set $top (i32.add (local.get $frame) (i32.shl (i32.load offset=4 (local.get $at)) (i32.const 3))))
    (if (i32.gt_u (i32.add (local.get $top) (i32.const 8)) (local.get $heap)) (then (return (i32.const 0) (i64.const 0))))
    (i64.store (local.get $top) (i64.const 0))
    (local.set $top (i32.add (local.get $top) (i32.const 8)))
    (local.set $at (i32.add (local.get $at) (i32.const 8)))
    (loop $steps
      ;; A step puts at most one value on the stack, so there is always room for it after this.
      (if (i32.or (i32.eqz (local.get $left)) (i32.gt_u (i32.add (local.get $top) (i32.const 8)) (local.get $heap)))
        (then (return (i32.const 0) (i64.const 0))))
      (local.set $left (i32.sub (local.get $left) (i32.const 1)))
      (local.set $op (i32.load (local.get $at)))
      (local.set $at (i32.add (local.get $at) (i32.const 4)))

      ;; 0: a fixed value, in two numbers.
      (if (i32.eqz (local.get $op))
        (then
          (i64.store (local.get $top) (i64.load (local.get $at)))
          (local.set $at (i32.add (local.get $at) (i32.const 8)))
          (local.set $top (i32.add (local.get $top) (i32.const 8)))
          (br $steps)))
      ;; 1: a name.
      (if (i32.eq (local.get $op) (i32.const 1))
        (then
          (i64.store (local.get $top) (i64.load (i32.add (local.get $frame) (i32.shl (i32.load (local.get $at)) (i32.const 3)))))
          (local.set $at (i32.add (local.get $at) (i32.const 4)))
          (local.set $top (i32.add (local.get $top) (i32.const 8)))
          (br $steps)))
      ;; 2: gives a name its value.
      (if (i32.eq (local.get $op) (i32.const 2))
        (then
          (local.set $top (i32.sub (local.get $top) (i32.const 8)))
          (i64.store (i32.add (local.get $frame) (i32.shl (i32.load (local.get $at)) (i32.const 3))) (i64.load (local.get $top)))
          (local.set $at (i32.add (local.get $at) (i32.const 4)))
          (br $steps)))
      ;; 3: goes on somewhere else, so many bytes from here.
      (if (i32.eq (local.get $op) (i32.const 3))
        (then
          (local.set $at (i32.add (i32.add (local.get $at) (i32.const 4)) (i32.load (local.get $at))))
          (br $steps)))
      ;; 4: the same, unless what is on top is true.
      (if (i32.eq (local.get $op) (i32.const 4))
        (then
          (local.set $top (i32.sub (local.get $top) (i32.const 8)))
          (local.set $n (i32.load (local.get $at)))
          (local.set $at (i32.add (local.get $at) (i32.const 4)))
          (if (i64.eqz (i64.load (local.get $top))) (then (local.set $at (i32.add (local.get $at) (local.get $n)))))
          (br $steps)))
      ;; 5: a fixed text, which stands right here in the file.
      (if (i32.eq (local.get $op) (i32.const 5))
        (then
          (local.set $n (i32.load (local.get $at)))
          (local.set $at (i32.add (local.get $at) (i32.const 4)))
          (i64.store (local.get $top) (i64.or (i64.shl (i64.extend_i32_u (local.get $n)) (i64.const 32)) (i64.extend_i32_u (local.get $at))))
          (local.set $at (i32.add (local.get $at) (i32.shl (local.get $n) (i32.const 2))))
          (local.set $top (i32.add (local.get $top) (i32.const 8)))
          (br $steps)))
      ;; 6: another function. How many go in stands first in its code, and they are on the stack already. Its other names come behind them.
      (if (i32.eq (local.get $op) (i32.const 6))
        (then
          (local.set $n (i32.load (local.get $at)))
          (local.set $a (i64.or (i64.shl (i64.extend_i32_u (local.get $frame)) (i64.const 32)) (i64.extend_i32_u (i32.add (local.get $at) (i32.const 4)))))
          (local.set $frame (i32.sub (local.get $top) (i32.shl (i32.load (local.get $n)) (i32.const 3))))
          (local.set $top (i32.add (local.get $frame) (i32.shl (i32.load offset=4 (local.get $n)) (i32.const 3))))
          (if (i32.gt_u (i32.add (local.get $top) (i32.const 8)) (local.get $heap)) (then (return (i32.const 0) (i64.const 0))))
          (i64.store (local.get $top) (local.get $a))
          (local.set $top (i32.add (local.get $top) (i32.const 8)))
          (local.set $at (i32.add (local.get $n) (i32.const 8)))
          (br $steps)))
      ;; 7: back with what is on top. How many names there are says where it goes.
      (if (i32.eq (local.get $op) (i32.const 7))
        (then
          (local.set $b (i64.load (i32.sub (local.get $top) (i32.const 8))))
          (local.set $a (i64.load (i32.add (local.get $frame) (i32.shl (i32.load (local.get $at)) (i32.const 3)))))
          (if (i64.eqz (local.get $a)) (then (return (i32.const 1) (local.get $b))))
          (i64.store (local.get $frame) (local.get $b))
          (local.set $top (i32.add (local.get $frame) (i32.const 8)))
          (local.set $at (i32.wrap_i64 (local.get $a)))
          (local.set $frame (i32.wrap_i64 (i64.shr_u (local.get $a) (i64.const 32))))
          (br $steps)))
      ;; 8: makes a list of what stands on the stack. On top is how many.
      (if (i32.eq (local.get $op) (i32.const 8))
        (then
          (local.set $top (i32.sub (local.get $top) (i32.const 8)))
          (local.set $n (i32.wrap_i64 (i64.load (local.get $top))))
          (local.set $a (i64.shl (i64.load (local.get $top)) (i64.const 32)))
          (if (i32.gt_u (i32.add (local.get $top) (i32.shl (local.get $n) (i32.const 3))) (local.get $heap)) (then (return (i32.const 0) (i64.const 0))))
          (loop $items
            (if (local.get $n)
              (then
                (local.set $n (i32.sub (local.get $n) (i32.const 1)))
                (local.set $top (i32.sub (local.get $top) (i32.const 8)))
                (local.set $heap (i32.sub (local.get $heap) (i32.const 8)))
                (i64.store (local.get $heap) (i64.load (local.get $top)))
                (br $items))))
          (i64.store (local.get $top) (i64.or (local.get $a) (i64.extend_i32_u (local.get $heap))))
          (local.set $top (i32.add (local.get $top) (i32.const 8)))
          (br $steps)))

      ;; From here on each takes what is on top, and puts what comes out in its place.
      (local.set $a (i64.load (i32.sub (local.get $top) (i32.const 8))))
      ;; 9: turns true and false around.
      (if (i32.eq (local.get $op) (i32.const 9))
        (then
          (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.extend_i32_u (i64.eqz (local.get $a))))
          (br $steps)))
      ;; 10: how many there are in a text or a list.
      (if (i32.eq (local.get $op) (i32.const 10))
        (then
          (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.shr_u (local.get $a) (i64.const 32)))
          (br $steps)))
      ;; 11: one item of a list, or one field, by its place.
      (if (i32.eq (local.get $op) (i32.const 11))
        (then
          (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.load (i32.add (i32.wrap_i64 (local.get $a)) (i32.shl (i32.load (local.get $at)) (i32.const 3)))))
          (local.set $at (i32.add (local.get $at) (i32.const 4)))
          (br $steps)))
      ;; 12: all but the first. There is one less, and it begins 8 bytes later.
      (if (i32.eq (local.get $op) (i32.const 12))
        (then
          (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.sub (local.get $a) (i64.const 4294967288)))
          (br $steps)))
      ;; 13: a number in digits, written from the last one on.
      (if (i32.eq (local.get $op) (i32.const 13))
        (then
          (if (i32.gt_u (i32.add (local.get $top) (i32.const 84)) (local.get $heap)) (then (return (i32.const 0) (i64.const 0))))
          (local.set $b (local.get $a))
          (if (i64.lt_s (local.get $b) (i64.const 0)) (then (local.set $b (i64.sub (i64.const 0) (local.get $b)))))
          (local.set $n (i32.const 0))
          (loop $digits
            (local.set $heap (i32.sub (local.get $heap) (i32.const 4)))
            (local.set $n (i32.add (local.get $n) (i32.const 1)))
            (i32.store (local.get $heap) (i32.add (i32.const 48) (i32.wrap_i64 (i64.rem_u (local.get $b) (i64.const 10)))))
            (local.set $b (i64.div_u (local.get $b) (i64.const 10)))
            (br_if $digits (i32.eqz (i64.eqz (local.get $b)))))
          (if (i64.lt_s (local.get $a) (i64.const 0))
            (then
              (local.set $heap (i32.sub (local.get $heap) (i32.const 4)))
              (local.set $n (i32.add (local.get $n) (i32.const 1)))
              (i32.store (local.get $heap) (i32.const 45))))
          (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.or (i64.shl (i64.extend_i32_u (local.get $n)) (i64.const 32)) (i64.extend_i32_u (local.get $heap))))
          ;; What stands in the heap begins at a multiple of 8.
          (local.set $heap (i32.and (local.get $heap) (i32.const -8)))
          (br $steps)))

      ;; From here on each takes two, and the left one lies below the right one.
      (local.set $top (i32.sub (local.get $top) (i32.const 8)))
      (local.set $b (local.get $a))
      (local.set $a (i64.load (i32.sub (local.get $top) (i32.const 8))))
      ;; 14 to 18: + - * / %. Nothing is divided by zero: the check of the file has seen to that, and this keeps it from ever being a trap.
      (if (i32.eq (local.get $op) (i32.const 14))
        (then (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.add (local.get $a) (local.get $b))) (br $steps)))
      (if (i32.eq (local.get $op) (i32.const 15))
        (then (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.sub (local.get $a) (local.get $b))) (br $steps)))
      (if (i32.eq (local.get $op) (i32.const 16))
        (then (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.mul (local.get $a) (local.get $b))) (br $steps)))
      (if (i32.eq (local.get $op) (i32.const 17))
        (then
          (if (i64.eqz (local.get $b)) (then (return (i32.const 0) (i64.const 0))))
          (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.div_s (local.get $a) (local.get $b))) (br $steps)))
      (if (i32.eq (local.get $op) (i32.const 18))
        (then
          (if (i64.eqz (local.get $b)) (then (return (i32.const 0) (i64.const 0))))
          (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.rem_s (local.get $a) (local.get $b))) (br $steps)))
      ;; 19: whether both are the same number. 20: whether the left one is less.
      (if (i32.eq (local.get $op) (i32.const 19))
        (then (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.extend_i32_u (i64.eq (local.get $a) (local.get $b)))) (br $steps)))
      (if (i32.eq (local.get $op) (i32.const 20))
        (then (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.extend_i32_u (i64.lt_s (local.get $a) (local.get $b)))) (br $steps)))
      ;; 21: the first ones of a text or a list, as many as the right one says, or all.
      (if (i32.eq (local.get $op) (i32.const 21))
        (then
          (if (i64.lt_s (local.get $b) (i64.shr_u (local.get $a) (i64.const 32)))
            (then (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.or (i64.shl (local.get $b) (i64.const 32)) (i64.extend_i32_u (i32.wrap_i64 (local.get $a)))))))
          (br $steps)))
      ;; 22: whether two texts are the same. Nothing is one too, with a length that no text has.
      (if (i32.eq (local.get $op) (i32.const 22))
        (then
          (local.set $n (i32.wrap_i64 (i64.shr_u (local.get $a) (i64.const 32))))
          (local.set $from (i32.wrap_i64 (local.get $a)))
          (local.set $to (i32.wrap_i64 (local.get $b)))
          (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.const 1))
          (br_if $steps (i64.eq (local.get $a) (local.get $b)))
          (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.const 0))
          (br_if $steps (i32.ne (local.get $n) (i32.wrap_i64 (i64.shr_u (local.get $b) (i64.const 32)))))
          ;; Each letter counts as a step, so that a long text takes its time.
          (if (i32.le_u (local.get $left) (local.get $n)) (then (return (i32.const 0) (i64.const 0))))
          (local.set $left (i32.sub (local.get $left) (local.get $n)))
          (loop $letters
            (if (local.get $n)
              (then
                (br_if $steps (i32.ne (i32.load (local.get $from)) (i32.load (local.get $to))))
                (local.set $n (i32.sub (local.get $n) (i32.const 1)))
                (local.set $from (i32.add (local.get $from) (i32.const 4)))
                (local.set $to (i32.add (local.get $to) (i32.const 4)))
                (br $letters))))
          (i64.store (i32.sub (local.get $top) (i32.const 8)) (i64.const 1))
          (br $steps)))
      ;; 23: one text or list behind the other. What follows is how many numbers one item takes, 1 for a letter and 2 for a value.
      (if (i32.eq (local.get $op) (i32.const 23))
        (then
          (local.set $op (i32.load (local.get $at)))
          (local.set $at (i32.add (local.get $at) (i32.const 4)))
          (local.set $n (i32.mul (local.get $op) (i32.wrap_i64 (i64.shr_u (local.get $a) (i64.const 32)))))
          (local.set $op (i32.mul (local.get $op) (i32.wrap_i64 (i64.shr_u (local.get $b) (i64.const 32)))))
          ;; The sum could be too large for 32 bits, and in 64 it can't.
          (if (i64.gt_u
                (i64.add (i64.shl (i64.add (i64.extend_i32_u (local.get $n)) (i64.extend_i32_u (local.get $op))) (i64.const 2)) (i64.extend_i32_u (i32.add (local.get $top) (i32.const 8))))
                (i64.extend_i32_u (local.get $heap)))
            (then (return (i32.const 0) (i64.const 0))))
          (local.set $heap (i32.and (i32.sub (local.get $heap) (i32.shl (i32.add (local.get $n) (local.get $op)) (i32.const 2))) (i32.const -8)))
          (local.set $to (local.get $heap))
          (local.set $from (i32.wrap_i64 (local.get $a)))
          (loop $left_one
            (if (local.get $n)
              (then
                (i32.store (local.get $to) (i32.load (local.get $from)))
                (local.set $n (i32.sub (local.get $n) (i32.const 1)))
                (local.set $from (i32.add (local.get $from) (i32.const 4)))
                (local.set $to (i32.add (local.get $to) (i32.const 4)))
                (br $left_one))))
          (local.set $from (i32.wrap_i64 (local.get $b)))
          (loop $right_one
            (if (local.get $op)
              (then
                (i32.store (local.get $to) (i32.load (local.get $from)))
                (local.set $op (i32.sub (local.get $op) (i32.const 1)))
                (local.set $from (i32.add (local.get $from) (i32.const 4)))
                (local.set $to (i32.add (local.get $to) (i32.const 4)))
                (br $right_one))))
          (i64.store (i32.sub (local.get $top) (i32.const 8))
            (i64.or
              (i64.shl (i64.add (i64.shr_u (local.get $a) (i64.const 32)) (i64.shr_u (local.get $b) (i64.const 32))) (i64.const 32))
              (i64.extend_i32_u (local.get $heap))))
          (br $steps))))
    ;; No other step exists, and the check of the file has seen to that.
    (i32.const 0) (i64.const 0)))
