From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0016 : check 122474 14000000001 15000000000 (-1074)%Z (-14168)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
