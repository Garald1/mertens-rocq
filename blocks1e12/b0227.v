From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0227 : check 593295 350000000001 352000000000 (-116768)%Z (-100763)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
