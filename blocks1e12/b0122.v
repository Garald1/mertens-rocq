From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0122 : check 376828 140000000001 142000000000 (-23135)%Z (-36279)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
