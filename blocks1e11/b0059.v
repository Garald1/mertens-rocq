From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0059 : check 240831 57000000001 58000000000 (-73002)%Z (-34825)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
