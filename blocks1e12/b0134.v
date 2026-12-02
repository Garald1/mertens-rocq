From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0134 : check 407430 164000000001 166000000000 (51974)%Z (67240)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
