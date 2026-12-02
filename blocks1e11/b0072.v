From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0072 : check 266458 70000000001 71000000000 (7917)%Z (19622)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
