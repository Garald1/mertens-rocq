From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0249 : check 629285 394000000001 396000000000 (65421)%Z (135351)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
