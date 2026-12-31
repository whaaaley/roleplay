;; What a compiler would make of `sendShare` in docs/shares.md, written by hand for the second trial.
;; It has no import and no global. It has a memory, since a list needs one. What was in it before makes no difference to a call: everything it uses comes in with the call, or is written first.
;; There is one function for each place where the procedure goes on after it asked for something.
;;
;; A person or a row is a number from 1 on, and 0 is Nothing. A text is a number the hooks gave it, since nothing here looks inside one.
(module
  ;; The hooks put the friends at 0, 16 bytes for each: the person as i64, and at 8 whether a friendship was found.
  ;; The core puts the new shares at 1024, 32 bytes for each: the bookmark at 0, the sender at 8, the receiver at 16 and the message at 24.
  (memory (export "memory") 1)

  ;; After both reads. Gives what to do, and with it the title and the url for the messages:
  ;; 0 NotFound, 1 Refused since one is no friend, 2 Refused by the table, 3 add the shares and send one message for each.
  ;; There are 1 to 50 friends.
  (func (export "found")
    (param $me i64) (param $member i32) (param $id i64) (param $message i32)
    (param $there i32) (param $owner i64) (param $title i32) (param $url i32) (param $count i32)
    (result i32 i32 i32)
    (local $at i32) (local $end i32) (local $out i32)
    ;; Nobody signed in, no such row, or not the owner.
    (if (i32.or (i32.or (i64.eqz (local.get $me)) (i32.eqz (local.get $there))) (i64.ne (local.get $owner) (local.get $me)))
      (then (return (i32.const 0) (i32.const 0) (i32.const 0))))
    (local.set $end (i32.shl (local.get $count) (i32.const 4)))
    ;; every (person of friends, …)
    (loop $every
      (if (i32.lt_u (local.get $at) (local.get $end))
        (then
          (if (i32.eqz (i32.load offset=8 (local.get $at)))
            (then (return (i32.const 1) (i32.const 0) (i32.const 0))))
          (local.set $at (i32.add (local.get $at) (i32.const 16)))
          (br $every))))
    ;; add: sender && friendOf(receiver) && member. The first two are known by now.
    (if (i32.eqz (local.get $member))
      (then (return (i32.const 2) (i32.const 0) (i32.const 0))))
    ;; for (receiver of friends)
    (local.set $at (i32.const 0))
    (local.set $out (i32.const 1024))
    (loop $for
      (if (i32.lt_u (local.get $at) (local.get $end))
        (then
          (i64.store (local.get $out) (local.get $id))
          (i64.store offset=8 (local.get $out) (local.get $me))
          (i64.store offset=16 (local.get $out) (i64.load (local.get $at)))
          (i32.store offset=24 (local.get $out) (local.get $message))
          (local.set $at (i32.add (local.get $at) (i32.const 16)))
          (local.set $out (i32.add (local.get $out) (i32.const 32)))
          (br $for))))
    (i32.const 3) (local.get $title) (local.get $url))

  ;; After the `together`. The outcome is 0 when it is stored, 1 when something it rested on had changed and nothing was written, and else nobody can tell.
  ;; Gives 0 to answer, 1 to start again, 2 when it failed, 3 when it is not known.
  (func (export "saved") (param $outcome i32) (param $tries i32) (result i32)
    (if (i32.eqz (local.get $outcome)) (then (return (i32.const 0))))
    (if (i32.and (i32.eq (local.get $outcome) (i32.const 1)) (i32.lt_u (local.get $tries) (i32.const 3)))
      (then (return (i32.const 1))))
    (if (i32.eq (local.get $outcome) (i32.const 1)) (then (return (i32.const 2))))
    (i32.const 3)))
