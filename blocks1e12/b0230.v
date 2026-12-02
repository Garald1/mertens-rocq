From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0230 : check 598331 356000000001 358000000000 (-53239)%Z (-41995)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
