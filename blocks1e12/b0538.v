From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0538 : check 986914 972000000001 974000000000 (46275)%Z (45262)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
