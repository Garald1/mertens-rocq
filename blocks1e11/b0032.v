From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0032 : check 176068 30000000001 31000000000 (42411)%Z (34234)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
