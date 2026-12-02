From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0127 : check 389871 150000000001 152000000000 (-107825)%Z (-18146)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
