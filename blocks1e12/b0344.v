From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0344 : check 765506 584000000001 586000000000 (-143841)%Z (-34924)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
