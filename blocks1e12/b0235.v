From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0235 : check 606630 366000000001 368000000000 (11968)%Z (4214)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
