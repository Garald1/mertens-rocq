From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0232 : check 601664 360000000001 362000000000 (-86670)%Z (-71563)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
