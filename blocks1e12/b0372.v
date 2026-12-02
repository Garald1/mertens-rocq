From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0372 : check 801249 640000000001 642000000000 (104431)%Z (112295)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
