From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0327 : check 742967 550000000001 552000000000 (-141917)%Z (-147024)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
