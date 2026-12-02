From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0018 : check 130384 16000000001 17000000000 (-28442)%Z (-15280)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
