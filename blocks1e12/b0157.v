From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0157 : check 460434 210000000001 212000000000 (-12808)%Z (-18636)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
