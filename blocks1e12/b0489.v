From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0489 : check 935948 874000000001 876000000000 (6296)%Z (-2342)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
