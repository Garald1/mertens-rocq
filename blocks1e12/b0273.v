From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0273 : check 666333 442000000001 444000000000 (-4650)%Z (59979)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
