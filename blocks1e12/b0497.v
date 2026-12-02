From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0497 : check 944457 890000000001 892000000000 (-26549)%Z (-73121)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
