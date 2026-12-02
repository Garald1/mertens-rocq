From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0276 : check 670820 448000000001 450000000000 (70504)%Z (50002)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
