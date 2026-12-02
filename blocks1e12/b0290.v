From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0290 : check 691375 476000000001 478000000000 (35457)%Z (48160)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
