From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0485 : check 931665 866000000001 868000000000 (-46342)%Z (27748)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
