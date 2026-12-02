From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0502 : check 949736 900000000001 902000000000 (10991)%Z (24616)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
