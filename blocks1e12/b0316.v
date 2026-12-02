From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0316 : check 728010 528000000001 530000000000 (-58914)%Z (-84462)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
