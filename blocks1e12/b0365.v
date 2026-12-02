From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0365 : check 792464 626000000001 628000000000 (80393)%Z (67012)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
