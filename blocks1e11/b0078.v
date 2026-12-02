From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0078 : check 277488 76000000001 77000000000 (48193)%Z (14831)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
