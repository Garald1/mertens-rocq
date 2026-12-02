From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0279 : check 675277 454000000001 456000000000 (-10810)%Z (-33691)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
