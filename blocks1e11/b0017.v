From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0017 : check 126491 15000000001 16000000000 (-14168)%Z (-28442)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
