From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0298 : check 702851 492000000001 494000000000 (34009)%Z (67872)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
