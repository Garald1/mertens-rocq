From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0045 : check 209761 43000000001 44000000000 (26008)%Z (27973)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
