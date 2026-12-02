From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0008 : check 88129 7725038630 7766842813 (43947)%Z (50286)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
