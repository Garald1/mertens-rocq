From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0123 : check 379473 142000000001 144000000000 (-36279)%Z (-39491)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
