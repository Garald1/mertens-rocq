From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0084 : check 288097 82000000001 83000000000 (6919)%Z (-7028)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
