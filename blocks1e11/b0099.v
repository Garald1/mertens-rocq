From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0099 : check 313049 97000000001 98000000000 (-50527)%Z (-71198)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
