From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0111 : check 346410 118000000001 120000000000 (26078)%Z (72840)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
