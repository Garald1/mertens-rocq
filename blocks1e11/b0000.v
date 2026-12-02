From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0000 : check 31622 1 1000000000 (0)%Z (-222)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
