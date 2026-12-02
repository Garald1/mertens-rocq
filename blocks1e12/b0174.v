From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0174 : check 495983 244000000001 246000000000 (-67986)%Z (-67648)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
