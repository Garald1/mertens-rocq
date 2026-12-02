From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0229 : check 596657 354000000001 356000000000 (-70680)%Z (-53239)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
