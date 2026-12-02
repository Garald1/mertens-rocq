From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0268 : check 658786 432000000001 434000000000 (18988)%Z (16750)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
