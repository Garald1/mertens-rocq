From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0399 : check 834266 694000000001 696000000000 (66765)%Z (127464)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
