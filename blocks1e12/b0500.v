From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0500 : check 947628 896000000001 898000000000 (-47463)%Z (-2622)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
