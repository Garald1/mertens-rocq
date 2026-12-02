From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0093 : check 303315 91000000001 92000000000 (-11606)%Z (-6349)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
