From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0109 : check 340587 114000000001 116000000000 (126453)%Z (58045)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
