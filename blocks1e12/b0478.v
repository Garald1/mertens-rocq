From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0478 : check 924121 852000000001 854000000000 (-165120)%Z (-85601)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
