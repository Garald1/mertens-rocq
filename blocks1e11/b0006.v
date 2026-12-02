From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0006 : check 83666 6000000001 7000000000 (-8485)%Z (-6355)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
