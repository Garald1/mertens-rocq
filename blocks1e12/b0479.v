From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0479 : check 925202 854000000001 856000000000 (-85601)%Z (-42199)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
