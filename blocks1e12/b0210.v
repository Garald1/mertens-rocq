From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0210 : check 563914 316000000001 318000000000 (21231)%Z (-35448)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
