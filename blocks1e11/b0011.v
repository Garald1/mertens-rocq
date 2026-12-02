From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0011 : check 100000 9000000001 10000000000 (-1892)%Z (-33722)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
