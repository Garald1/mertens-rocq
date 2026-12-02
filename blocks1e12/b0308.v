From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0308 : check 716937 512000000001 514000000000 (23356)%Z (26931)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
