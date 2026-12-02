From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0121 : check 374165 138000000001 140000000000 (6960)%Z (-23135)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
