From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0118 : check 366060 132000000001 134000000000 (-96802)%Z (-79983)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
