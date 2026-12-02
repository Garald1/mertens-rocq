From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0541 : check 989949 978000000001 980000000000 (31285)%Z (47242)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
