From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0185 : check 517687 266000000001 268000000000 (122348)%Z (110136)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
