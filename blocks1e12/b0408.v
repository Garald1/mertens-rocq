From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0408 : check 844985 712000000001 714000000000 (225153)%Z (229106)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
