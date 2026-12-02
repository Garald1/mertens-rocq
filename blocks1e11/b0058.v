From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0058 : check 238746 56000000001 57000000000 (-51689)%Z (-73002)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
