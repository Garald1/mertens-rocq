From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0046 : check 212132 44000000001 45000000000 (27973)%Z (11464)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
