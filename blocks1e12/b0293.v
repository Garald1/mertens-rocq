From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0293 : check 695701 482000000001 484000000000 (101174)%Z (95189)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
