From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0513 : check 961249 922000000001 924000000000 (26859)%Z (55176)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
