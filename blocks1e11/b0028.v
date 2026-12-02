From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0028 : check 164316 26000000001 27000000000 (18856)%Z (4548)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
