From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0040 : check 197484 38000000001 39000000000 (-74923)%Z (-37830)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
