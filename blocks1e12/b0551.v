From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0551 : check 1000000 998000000001 1000000000000 (97398)%Z (62366)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
