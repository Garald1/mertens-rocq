From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0386 : check 818535 668000000001 670000000000 (240338)%Z (231453)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
