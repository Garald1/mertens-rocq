From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0300 : check 705691 496000000001 498000000000 (23765)%Z (32188)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
