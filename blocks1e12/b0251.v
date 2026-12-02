From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0251 : check 632455 398000000001 400000000000 (124685)%Z (202631)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
