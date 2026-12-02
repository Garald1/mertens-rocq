From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0402 : check 837854 700000000001 702000000000 (111011)%Z (99979)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
