From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0027 : check 161245 25000000001 26000000000 (-856)%Z (18856)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
