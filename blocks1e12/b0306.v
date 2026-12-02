From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0306 : check 714142 508000000001 510000000000 (37500)%Z (-4363)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
