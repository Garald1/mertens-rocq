From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0021 : check 141421 19000000001 20000000000 (41314)%Z (48723)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
