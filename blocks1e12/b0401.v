From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0401 : check 836660 698000000001 700000000000 (97941)%Z (111011)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
