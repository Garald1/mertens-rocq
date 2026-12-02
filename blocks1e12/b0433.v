From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0433 : check 874070 762000000001 764000000000 (-146193)%Z (-95138)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
