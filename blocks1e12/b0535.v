From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0535 : check 983869 966000000001 968000000000 (-43392)%Z (-44096)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
