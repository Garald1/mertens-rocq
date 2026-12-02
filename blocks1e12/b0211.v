From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0211 : check 565685 318000000001 320000000000 (-35448)%Z (-82124)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
