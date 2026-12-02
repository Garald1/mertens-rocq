From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0350 : check 773304 596000000001 598000000000 (-85486)%Z (-19217)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
