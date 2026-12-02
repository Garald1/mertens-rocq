From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0146 : check 435889 188000000001 190000000000 (56336)%Z (76015)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
