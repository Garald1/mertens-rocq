From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0089 : check 296647 87000000001 88000000000 (-19352)%Z (-5126)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
