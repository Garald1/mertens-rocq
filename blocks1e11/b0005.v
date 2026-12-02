From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0005 : check 77459 5000000001 6000000000 (4625)%Z (-8485)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
