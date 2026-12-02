From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0173 : check 493963 242000000001 244000000000 (-144674)%Z (-67986)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
