From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0079 : check 279284 77000000001 78000000000 (14831)%Z (23548)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
