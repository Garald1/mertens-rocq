From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0282 : check 679705 460000000001 462000000000 (-89232)%Z (-96984)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
