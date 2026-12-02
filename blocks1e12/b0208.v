From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0208 : check 560357 312000000001 314000000000 (30533)%Z (63136)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
