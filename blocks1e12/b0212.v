From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0212 : check 567450 320000000001 322000000000 (-82124)%Z (-70916)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
