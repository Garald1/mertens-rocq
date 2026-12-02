From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0102 : check 319374 100000000001 102000000000 (-87856)%Z (-92162)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
