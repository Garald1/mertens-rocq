From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0177 : check 501996 250000000001 252000000000 (29206)%Z (38870)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
