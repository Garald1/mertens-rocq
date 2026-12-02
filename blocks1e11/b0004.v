From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0004 : check 70710 4000000001 5000000000 (-11741)%Z (4625)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
