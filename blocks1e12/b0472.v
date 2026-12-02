From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0472 : check 917605 840000000001 842000000000 (-191222)%Z (-153490)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
