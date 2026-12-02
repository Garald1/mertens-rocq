From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0403 : check 839047 702000000001 704000000000 (99979)%Z (106471)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
