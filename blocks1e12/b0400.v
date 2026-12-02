From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0400 : check 835463 696000000001 698000000000 (127464)%Z (97941)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
