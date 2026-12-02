From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0284 : check 682641 464000000001 466000000000 (-85165)%Z (-47947)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
