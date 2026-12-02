From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0356 : check 781024 608000000001 610000000000 (-98124)%Z (-32466)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
