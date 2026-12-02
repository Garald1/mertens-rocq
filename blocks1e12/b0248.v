From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0248 : check 627694 392000000001 394000000000 (106577)%Z (65421)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
