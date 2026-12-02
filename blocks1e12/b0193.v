From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0193 : check 532916 282000000001 284000000000 (84573)%Z (67257)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
