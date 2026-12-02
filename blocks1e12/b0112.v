From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0112 : check 349284 120000000001 122000000000 (72840)%Z (37982)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
