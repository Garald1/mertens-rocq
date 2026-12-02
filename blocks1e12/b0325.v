From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0325 : check 740270 546000000001 548000000000 (-149308)%Z (-148198)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
