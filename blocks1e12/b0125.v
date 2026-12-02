From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0125 : check 384707 146000000001 148000000000 (-86849)%Z (-109720)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
