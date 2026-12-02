From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0338 : check 757627 572000000001 574000000000 (-138091)%Z (-135486)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
