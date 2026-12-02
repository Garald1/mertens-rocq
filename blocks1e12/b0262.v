From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0262 : check 649615 420000000001 422000000000 (110674)%Z (83761)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
