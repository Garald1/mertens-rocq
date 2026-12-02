From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0044 : check 207364 42000000001 43000000000 (12358)%Z (26008)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
