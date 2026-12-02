From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0501 : check 948683 898000000001 900000000000 (-2622)%Z (10991)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
