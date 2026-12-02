From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0341 : check 761577 578000000001 580000000000 (-184406)%Z (-118576)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
