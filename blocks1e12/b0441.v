From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0441 : check 883176 778000000001 780000000000 (-244112)%Z (-246565)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
