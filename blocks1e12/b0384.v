From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0384 : check 816088 664000000001 666000000000 (294091)%Z (254754)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
