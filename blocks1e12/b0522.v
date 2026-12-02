From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0522 : check 970566 940000000001 942000000000 (-16530)%Z (1811)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
