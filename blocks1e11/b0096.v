From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0096 : check 308220 94000000001 95000000000 (-52475)%Z (-74235)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
