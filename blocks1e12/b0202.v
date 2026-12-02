From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0202 : check 549545 300000000001 302000000000 (133609)%Z (111710)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
