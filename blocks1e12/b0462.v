From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0462 : check 906642 820000000001 822000000000 (-203763)%Z (-245996)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
