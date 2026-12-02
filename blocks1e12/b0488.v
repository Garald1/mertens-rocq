From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0488 : check 934879 872000000001 874000000000 (-4383)%Z (6296)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
