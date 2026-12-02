From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0107 : check 334664 110000000001 112000000000 (154370)%Z (120204)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
