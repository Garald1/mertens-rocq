From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0001 : check 44721 1000000001 2000000000 (-222)%Z (6556)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
