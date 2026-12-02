From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0007 : check 87892 7000000001 7725038629 (-6355)%Z (43947)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
