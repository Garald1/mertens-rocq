From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0395 : check 829457 686000000001 688000000000 (233554)%Z (157010)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
