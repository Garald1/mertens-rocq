From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0387 : check 819756 670000000001 672000000000 (231453)%Z (222129)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
