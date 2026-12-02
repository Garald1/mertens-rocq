From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0542 : check 990959 980000000001 982000000000 (47242)%Z (38971)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
