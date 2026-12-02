From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0026 : check 158113 24000000001 25000000000 (-37546)%Z (-856)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
