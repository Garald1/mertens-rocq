From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0509 : check 957078 914000000001 916000000000 (106859)%Z (58640)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
