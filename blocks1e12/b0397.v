From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0397 : check 831865 690000000001 692000000000 (60232)%Z (61935)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
