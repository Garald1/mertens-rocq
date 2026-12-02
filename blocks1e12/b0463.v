From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0463 : check 907744 822000000001 824000000000 (-245996)%Z (-228773)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
