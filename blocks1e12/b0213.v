From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0213 : check 569209 322000000001 324000000000 (-70916)%Z (-150828)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
