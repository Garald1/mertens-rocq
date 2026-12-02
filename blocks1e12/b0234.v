From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0234 : check 604979 364000000001 366000000000 (-30969)%Z (11968)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
