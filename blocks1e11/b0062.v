From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0062 : check 246981 60000000001 61000000000 (-56841)%Z (-47342)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
