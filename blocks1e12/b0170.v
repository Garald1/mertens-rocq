From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0170 : check 487852 236000000001 238000000000 (-63759)%Z (-84507)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
