From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0031 : check 173205 29000000001 30000000000 (4307)%Z (42411)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
