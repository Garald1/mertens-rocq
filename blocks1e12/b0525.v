From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0525 : check 973652 946000000001 948000000000 (-34998)%Z (-63016)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
