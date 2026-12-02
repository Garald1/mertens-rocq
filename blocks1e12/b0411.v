From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0411 : check 848528 718000000001 720000000000 (207366)%Z (290334)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
