From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0297 : check 701427 490000000001 492000000000 (84785)%Z (34009)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
