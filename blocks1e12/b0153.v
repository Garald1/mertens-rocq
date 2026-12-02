From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0153 : check 451663 202000000001 204000000000 (-8155)%Z (40043)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
