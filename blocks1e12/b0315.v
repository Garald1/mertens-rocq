From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0315 : check 726636 526000000001 528000000000 (-8131)%Z (-58914)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
