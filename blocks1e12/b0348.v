From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0348 : check 770713 592000000001 594000000000 (-127320)%Z (-90561)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
