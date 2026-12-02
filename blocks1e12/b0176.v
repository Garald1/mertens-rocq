From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0176 : check 500000 248000000001 250000000000 (21791)%Z (29206)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
