From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0136 : check 412310 168000000001 170000000000 (71464)%Z (69867)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
