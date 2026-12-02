From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0219 : check 579655 334000000001 336000000000 (-238914)%Z (-220013)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
