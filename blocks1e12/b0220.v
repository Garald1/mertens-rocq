From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0220 : check 581377 336000000001 338000000000 (-220013)%Z (-214745)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
