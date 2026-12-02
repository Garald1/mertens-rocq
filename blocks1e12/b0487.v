From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0487 : check 933809 870000000001 872000000000 (24383)%Z (-4383)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
