From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0168 : check 483735 232000000001 234000000000 (19657)%Z (819)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
