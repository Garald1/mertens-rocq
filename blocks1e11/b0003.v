From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0003 : check 63245 3000000001 4000000000 (7452)%Z (-11741)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
