From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0445 : check 887693 786000000001 788000000000 (-156720)%Z (-164681)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
