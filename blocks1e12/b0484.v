From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0484 : check 930591 864000000001 866000000000 (-15696)%Z (-46342)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
