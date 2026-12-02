From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0514 : check 962288 924000000001 926000000000 (55176)%Z (73114)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
