From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0030 : check 170293 28000000001 29000000000 (1471)%Z (4307)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
