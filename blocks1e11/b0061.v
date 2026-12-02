From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0061 : check 244948 59000000001 60000000000 (-23762)%Z (-56841)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
