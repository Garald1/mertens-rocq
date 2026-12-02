From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0336 : check 754983 568000000001 570000000000 (-161649)%Z (-126833)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
