From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0373 : check 802496 642000000001 644000000000 (112295)%Z (62921)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
