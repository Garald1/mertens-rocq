From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0385 : check 817312 666000000001 668000000000 (254754)%Z (240338)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
