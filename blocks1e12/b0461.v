From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0461 : check 905538 818000000001 820000000000 (-207852)%Z (-203763)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
