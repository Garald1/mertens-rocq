From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0322 : check 736206 540000000001 542000000000 (-176270)%Z (-120618)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
