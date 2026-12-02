From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0103 : check 322490 102000000001 104000000000 (-92162)%Z (-29583)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
