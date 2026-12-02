From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0158 : check 462601 212000000001 214000000000 (-18636)%Z (-58113)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
