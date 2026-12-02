From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0130 : check 397492 156000000001 158000000000 (-1007)%Z (23489)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
