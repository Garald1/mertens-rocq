From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0496 : check 943398 888000000001 890000000000 (-65929)%Z (-26549)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
