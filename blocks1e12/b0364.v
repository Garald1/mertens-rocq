From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0364 : check 791201 624000000001 626000000000 (91149)%Z (80393)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
