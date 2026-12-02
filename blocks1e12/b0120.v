From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0120 : check 371483 136000000001 138000000000 (-44075)%Z (6960)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
