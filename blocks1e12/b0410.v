From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0410 : check 847348 716000000001 718000000000 (215847)%Z (207366)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
