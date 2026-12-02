From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0012 : check 104880 10000000001 11000000000 (-33722)%Z (-578)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
