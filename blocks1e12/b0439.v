From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0439 : check 880908 774000000001 776000000000 (-227328)%Z (-219950)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
