From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0396 : check 830662 688000000001 690000000000 (157010)%Z (60232)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
