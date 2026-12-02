From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0086 : check 291547 84000000001 85000000000 (-11074)%Z (-2672)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
