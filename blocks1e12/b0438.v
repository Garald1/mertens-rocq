From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0438 : check 879772 772000000001 774000000000 (-247168)%Z (-227328)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
