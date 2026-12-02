From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0124 : check 382099 144000000001 146000000000 (-39491)%Z (-86849)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
