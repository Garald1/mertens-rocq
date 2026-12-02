From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0328 : check 744311 552000000001 554000000000 (-147024)%Z (-118738)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
