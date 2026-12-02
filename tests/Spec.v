From Stdlib Require Import ZArith Uint63 PArray.
From Mertens Require Import Kernel.
Open Scope uint63_scope.
(* specialised: no closure, 4-unrolled *)
Fixpoint itu (d : nat) (p j w stop : int) (a : array int) : array int :=
  if j <? stop then
    match d with
    | O => let a := upd p j a in let j := j + p in
           if j <? stop then let a := upd p j a in let j := j + p in
           if j <? stop then let a := upd p j a in let j := j + p in
           if j <? stop then upd p j a else a else a else a
    | S d' => let h := w >> 1 in itu d' p (j + h) h stop (itu d' p j h stop a)
    end
  else a.
Definition gen (a : array int) := loop (upd 17) 0 17 L (loop (upd 19) 0 19 L (loop (upd 23) 0 23 L (loop (upd 29) 0 29 L a))).
Definition spe (a : array int) := itu 20 17 0 (17 * 4 << 20) L (itu 20 19 0 (19*4 << 20) L (itu 20 23 0 (23*4 << 20) L (itu 20 29 0 (29*4<<20) L a))).
Definition rep (f : array int -> array int) := f (f (f (f (f (f (f (f (copy pattern)))))))).
Eval vm_compute in pattern.[0].
Time Eval vm_compute in (rep gen).[17].
Time Eval vm_compute in (rep spe).[17].
Time Eval vm_compute in (rep gen).[17].
Time Eval vm_compute in (rep spe).[17].
Time Eval vm_compute in (rep gen).[17].
Time Eval vm_compute in (rep spe).[17].
