From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0337 : check 756306 570000000001 572000000000 (-126833)%Z (-138091)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
