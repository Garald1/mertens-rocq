From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0367 : check 794984 630000000001 632000000000 (40146)%Z (30480)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
