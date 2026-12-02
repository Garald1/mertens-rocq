From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0366 : check 793725 628000000001 630000000000 (67012)%Z (40146)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
