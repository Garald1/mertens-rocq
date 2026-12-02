From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0379 : check 809938 654000000001 656000000000 (209657)%Z (211475)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
