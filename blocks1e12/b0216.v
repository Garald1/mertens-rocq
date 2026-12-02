From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0216 : check 574456 328000000001 330000000000 (-187397)%Z (-257128)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
