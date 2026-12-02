From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0516 : check 964365 928000000001 930000000000 (71987)%Z (47654)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
