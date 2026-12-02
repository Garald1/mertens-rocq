From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0041 : check 200000 39000000001 40000000000 (-37830)%Z (-25295)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
