From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0091 : check 300000 89000000001 90000000000 (-22027)%Z (-5554)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
