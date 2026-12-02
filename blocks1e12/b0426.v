From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0426 : check 866025 748000000001 750000000000 (-48242)%Z (-82721)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
