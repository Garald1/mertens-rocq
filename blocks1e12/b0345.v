From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0345 : check 766811 586000000001 588000000000 (-34924)%Z (-42339)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
