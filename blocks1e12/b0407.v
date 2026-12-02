From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0407 : check 843800 710000000001 712000000000 (158560)%Z (225153)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
