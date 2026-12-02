From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0520 : check 968504 936000000001 938000000000 (34877)%Z (58575)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
