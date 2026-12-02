From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0354 : check 778460 604000000001 606000000000 (-70065)%Z (-77310)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
