From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0207 : check 558569 310000000001 312000000000 (61938)%Z (30533)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
