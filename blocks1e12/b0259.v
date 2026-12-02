From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0259 : check 644980 414000000001 416000000000 (84734)%Z (118971)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
