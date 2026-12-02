From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0236 : check 608276 368000000001 370000000000 (4214)%Z (-31450)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
