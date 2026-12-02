From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0347 : check 769415 590000000001 592000000000 (-90546)%Z (-127320)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
