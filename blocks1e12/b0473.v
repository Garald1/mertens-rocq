From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0473 : check 918694 842000000001 844000000000 (-153490)%Z (-171559)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
