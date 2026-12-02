From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0076 : check 273861 74000000001 75000000000 (54431)%Z (51397)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
