From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0454 : check 897775 804000000001 806000000000 (-217561)%Z (-206332)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
