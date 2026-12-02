From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0280 : check 676756 456000000001 458000000000 (-33691)%Z (-10245)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
