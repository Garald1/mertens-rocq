From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0264 : check 652686 424000000001 426000000000 (83748)%Z (74730)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
