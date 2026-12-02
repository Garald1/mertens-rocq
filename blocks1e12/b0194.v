From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0194 : check 534789 284000000001 286000000000 (67257)%Z (43930)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
