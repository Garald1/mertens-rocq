From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0258 : check 643428 412000000001 414000000000 (93609)%Z (84734)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
