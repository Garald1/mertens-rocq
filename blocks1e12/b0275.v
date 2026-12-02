From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0275 : check 669328 446000000001 448000000000 (66066)%Z (70504)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
