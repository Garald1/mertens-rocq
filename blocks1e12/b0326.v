From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0326 : check 741619 548000000001 550000000000 (-148198)%Z (-141917)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
