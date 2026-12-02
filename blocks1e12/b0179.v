From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0179 : check 505964 254000000001 256000000000 (23717)%Z (40528)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
