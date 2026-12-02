From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0285 : check 684105 466000000001 468000000000 (-47947)%Z (-6888)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
