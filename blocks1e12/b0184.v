From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0184 : check 515751 264000000001 266000000000 (71576)%Z (122348)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
