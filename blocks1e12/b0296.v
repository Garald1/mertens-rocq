From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0296 : check 700000 488000000001 490000000000 (60268)%Z (84785)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
