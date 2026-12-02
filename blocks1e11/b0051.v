From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0051 : check 223606 49000000001 50000000000 (57201)%Z (54591)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
