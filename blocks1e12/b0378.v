From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0378 : check 808702 652000000001 654000000000 (232860)%Z (209657)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
