From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0321 : check 734846 538000000001 540000000000 (-202492)%Z (-176270)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
