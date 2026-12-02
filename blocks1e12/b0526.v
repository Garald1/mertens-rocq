From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0526 : check 974679 948000000001 950000000000 (-63016)%Z (-66773)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
