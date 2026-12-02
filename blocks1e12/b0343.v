From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0343 : check 764198 582000000001 584000000000 (-165975)%Z (-143841)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
