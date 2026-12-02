From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0247 : check 626099 390000000001 392000000000 (86595)%Z (106577)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
