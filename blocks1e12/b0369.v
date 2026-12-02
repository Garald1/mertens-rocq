From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0369 : check 797496 634000000001 636000000000 (29429)%Z (66320)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
