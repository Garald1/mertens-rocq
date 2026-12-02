From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0013 : check 109544 11000000001 12000000000 (-578)%Z (17878)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
