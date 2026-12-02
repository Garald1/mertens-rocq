From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0333 : check 750999 562000000001 564000000000 (-195046)%Z (-206327)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
