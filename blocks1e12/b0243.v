From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0243 : check 619677 382000000001 384000000000 (-56473)%Z (10829)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
