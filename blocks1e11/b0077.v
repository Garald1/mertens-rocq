From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0077 : check 275680 75000000001 76000000000 (51397)%Z (48193)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
