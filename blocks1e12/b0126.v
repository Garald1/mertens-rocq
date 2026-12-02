From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0126 : check 387298 148000000001 150000000000 (-109720)%Z (-107825)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
