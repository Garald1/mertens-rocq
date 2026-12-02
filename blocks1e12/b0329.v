From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0329 : check 745654 554000000001 556000000000 (-118738)%Z (-118363)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
