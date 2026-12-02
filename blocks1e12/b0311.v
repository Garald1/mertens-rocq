From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0311 : check 721110 518000000001 520000000000 (-61120)%Z (-33218)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
