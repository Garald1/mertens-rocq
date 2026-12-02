From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0037 : check 189736 35000000001 36000000000 (-128)%Z (-41870)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
