From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0257 : check 641872 410000000001 412000000000 (80270)%Z (93609)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
