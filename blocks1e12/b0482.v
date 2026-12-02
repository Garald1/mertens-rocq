From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0482 : check 928439 860000000001 862000000000 (-116418)%Z (-13634)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
