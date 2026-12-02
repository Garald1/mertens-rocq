From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0172 : check 491934 240000000001 242000000000 (-127060)%Z (-144674)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
