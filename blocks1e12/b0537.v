From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0537 : check 985900 970000000001 972000000000 (8385)%Z (46275)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
