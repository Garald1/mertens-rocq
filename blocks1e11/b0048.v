From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0048 : check 216794 46000000001 47000000000 (11188)%Z (29944)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
