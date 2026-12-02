From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0312 : check 722495 520000000001 522000000000 (-33218)%Z (-33874)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
