From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0088 : check 294957 86000000001 87000000000 (-24495)%Z (-19352)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
