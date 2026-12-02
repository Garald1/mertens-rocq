From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0491 : check 938083 878000000001 880000000000 (-12931)%Z (-33718)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
