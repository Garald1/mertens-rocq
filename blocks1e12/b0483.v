From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0483 : check 929516 862000000001 864000000000 (-13634)%Z (-15696)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
