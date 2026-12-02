From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0263 : check 651152 422000000001 424000000000 (83761)%Z (83748)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
