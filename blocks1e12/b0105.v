From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0105 : check 328633 106000000001 108000000000 (20408)%Z (119952)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
