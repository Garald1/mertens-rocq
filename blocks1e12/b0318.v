From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0318 : check 730753 532000000001 534000000000 (-142375)%Z (-184246)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
