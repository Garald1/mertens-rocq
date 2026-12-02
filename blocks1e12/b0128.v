From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0128 : check 392428 152000000001 154000000000 (-18146)%Z (59179)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
