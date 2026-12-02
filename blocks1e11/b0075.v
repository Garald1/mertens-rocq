From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0075 : check 272029 73000000001 74000000000 (56479)%Z (54431)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
