From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0490 : check 937016 876000000001 878000000000 (-2342)%Z (-12931)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
