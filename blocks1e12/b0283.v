From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0283 : check 681175 462000000001 464000000000 (-96984)%Z (-85165)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
