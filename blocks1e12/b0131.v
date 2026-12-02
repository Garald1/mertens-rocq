From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0131 : check 400000 158000000001 160000000000 (23489)%Z (40748)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
