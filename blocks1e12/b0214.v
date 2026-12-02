From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0214 : check 570964 324000000001 326000000000 (-150828)%Z (-199086)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
