From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0380 : check 811171 656000000001 658000000000 (211475)%Z (244302)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
