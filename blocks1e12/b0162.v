From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0162 : check 471168 220000000001 222000000000 (-119541)%Z (-139832)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
