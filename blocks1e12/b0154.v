From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0154 : check 453872 204000000001 206000000000 (40043)%Z (17544)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
