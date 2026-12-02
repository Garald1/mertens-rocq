From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0019 : check 134164 17000000001 18000000000 (-15280)%Z (5292)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
