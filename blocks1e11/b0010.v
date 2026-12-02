From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0010 : check 94868 8000000001 9000000000 (20001)%Z (-1892)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
