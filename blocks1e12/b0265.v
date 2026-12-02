From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0265 : check 654217 426000000001 428000000000 (74730)%Z (35514)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
