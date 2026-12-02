From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0015 : check 118321 13000000001 14000000000 (3426)%Z (-1074)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
