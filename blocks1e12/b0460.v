From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0460 : check 904433 816000000001 818000000000 (-204916)%Z (-207852)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
