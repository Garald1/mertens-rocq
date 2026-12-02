From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0057 : check 236643 55000000001 56000000000 (-42501)%Z (-51689)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
