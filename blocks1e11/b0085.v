From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0085 : check 289827 83000000001 84000000000 (-7028)%Z (-11074)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
