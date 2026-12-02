From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0132 : check 402492 160000000001 162000000000 (40748)%Z (23751)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
