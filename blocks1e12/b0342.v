From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0342 : check 762889 580000000001 582000000000 (-118576)%Z (-165975)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
