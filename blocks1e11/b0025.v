From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0025 : check 154919 23000000001 24000000000 (-56077)%Z (-37546)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
