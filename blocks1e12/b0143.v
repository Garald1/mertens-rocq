From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0143 : check 428952 182000000001 184000000000 (16300)%Z (36212)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
