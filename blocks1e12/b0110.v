From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0110 : check 343511 116000000001 118000000000 (58045)%Z (26078)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
