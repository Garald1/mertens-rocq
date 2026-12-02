From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0020 : check 137840 18000000001 19000000000 (5292)%Z (41314)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
