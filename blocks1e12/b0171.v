From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0171 : check 489897 238000000001 240000000000 (-84507)%Z (-127060)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
