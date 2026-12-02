From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0409 : check 846167 714000000001 716000000000 (229106)%Z (215847)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
