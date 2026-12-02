From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0499 : check 946572 894000000001 896000000000 (-88279)%Z (-47463)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
