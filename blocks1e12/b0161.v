From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0161 : check 469041 218000000001 220000000000 (-167001)%Z (-119541)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
