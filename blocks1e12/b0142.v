From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0142 : check 426614 180000000001 182000000000 (15718)%Z (16300)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
