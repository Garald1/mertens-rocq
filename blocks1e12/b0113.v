From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0113 : check 352136 122000000001 124000000000 (37982)%Z (-38293)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
