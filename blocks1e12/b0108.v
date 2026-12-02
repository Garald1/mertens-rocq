From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0108 : check 337638 112000000001 114000000000 (120204)%Z (126453)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
