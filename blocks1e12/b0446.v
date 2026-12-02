From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0446 : check 888819 788000000001 790000000000 (-164681)%Z (-135284)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
