From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0332 : check 749666 560000000001 562000000000 (-172601)%Z (-195046)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
