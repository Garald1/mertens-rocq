From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0189 : check 525357 274000000001 276000000000 (42533)%Z (19008)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
