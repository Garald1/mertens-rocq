From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0507 : check 954986 910000000001 912000000000 (78165)%Z (98811)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
