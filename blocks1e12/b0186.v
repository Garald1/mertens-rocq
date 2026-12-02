From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0186 : check 519615 268000000001 270000000000 (110136)%Z (76325)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
