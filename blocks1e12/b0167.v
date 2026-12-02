From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0167 : check 481663 230000000001 232000000000 (10032)%Z (19657)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
