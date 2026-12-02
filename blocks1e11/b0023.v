From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0023 : check 148323 21000000001 22000000000 (-4217)%Z (-22579)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
