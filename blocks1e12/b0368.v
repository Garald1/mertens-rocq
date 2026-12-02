From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0368 : check 796241 632000000001 634000000000 (30480)%Z (29429)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
