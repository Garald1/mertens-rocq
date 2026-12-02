From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0237 : check 609918 370000000001 372000000000 (-31450)%Z (-55000)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
