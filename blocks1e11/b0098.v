From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0098 : check 311448 96000000001 97000000000 (-55573)%Z (-50527)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
