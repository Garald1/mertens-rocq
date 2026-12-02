From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0215 : check 572712 326000000001 328000000000 (-199086)%Z (-187397)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
