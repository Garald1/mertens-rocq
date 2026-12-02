From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0498 : check 945515 892000000001 894000000000 (-73121)%Z (-88279)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
