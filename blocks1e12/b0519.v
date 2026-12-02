From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0519 : check 967470 934000000001 936000000000 (2700)%Z (34877)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
