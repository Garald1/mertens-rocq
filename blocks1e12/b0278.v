From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0278 : check 673795 452000000001 454000000000 (-611)%Z (-10810)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
