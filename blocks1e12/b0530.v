From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0530 : check 978774 956000000001 958000000000 (-60875)%Z (-98526)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
