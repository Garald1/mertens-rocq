From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0228 : check 594978 352000000001 354000000000 (-100763)%Z (-70680)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
