From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0289 : check 689927 474000000001 476000000000 (7794)%Z (35457)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
