From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0083 : check 286356 81000000001 82000000000 (-582)%Z (6919)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
