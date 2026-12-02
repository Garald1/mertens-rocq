From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0181 : check 509901 258000000001 260000000000 (73515)%Z (100460)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
