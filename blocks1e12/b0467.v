From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0467 : check 912140 830000000001 832000000000 (-194480)%Z (-210698)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
