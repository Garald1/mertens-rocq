From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0349 : check 772010 594000000001 596000000000 (-90561)%Z (-85486)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
