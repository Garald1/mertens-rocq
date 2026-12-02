From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0394 : check 828251 684000000001 686000000000 (168968)%Z (233554)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
