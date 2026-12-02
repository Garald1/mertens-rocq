From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0242 : check 618061 380000000001 382000000000 (-51112)%Z (-56473)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
