From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0024 : check 151657 22000000001 23000000000 (-22579)%Z (-56077)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
