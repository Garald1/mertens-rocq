From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0092 : check 301662 90000000001 91000000000 (-5554)%Z (-11606)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
