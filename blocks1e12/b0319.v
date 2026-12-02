From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0319 : check 732120 534000000001 536000000000 (-184246)%Z (-169964)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
