From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0274 : check 667832 444000000001 446000000000 (59979)%Z (66066)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
