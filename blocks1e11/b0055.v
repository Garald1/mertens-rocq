From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0055 : check 232379 53000000001 54000000000 (-14406)%Z (-29657)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
