From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0178 : check 503984 252000000001 254000000000 (38870)%Z (23717)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
