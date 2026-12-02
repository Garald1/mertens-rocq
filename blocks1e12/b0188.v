From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0188 : check 523450 272000000001 274000000000 (46773)%Z (42533)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
