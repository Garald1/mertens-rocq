From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0307 : check 715541 510000000001 512000000000 (-4363)%Z (23356)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
