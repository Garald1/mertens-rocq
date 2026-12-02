From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0056 : check 234520 54000000001 55000000000 (-29657)%Z (-42501)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
