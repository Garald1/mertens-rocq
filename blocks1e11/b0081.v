From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0081 : check 282842 79000000001 80000000000 (-14970)%Z (-1428)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
