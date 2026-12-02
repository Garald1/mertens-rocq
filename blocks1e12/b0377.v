From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0377 : check 807465 650000000001 652000000000 (199762)%Z (232860)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
