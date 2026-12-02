From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0381 : check 812403 658000000001 660000000000 (244302)%Z (303161)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
