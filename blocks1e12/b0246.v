From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0246 : check 624499 388000000001 390000000000 (65795)%Z (86595)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
