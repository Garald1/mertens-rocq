From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0355 : check 779743 606000000001 608000000000 (-77310)%Z (-98124)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
