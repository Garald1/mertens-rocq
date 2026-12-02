From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0549 : check 997997 994000000001 996000000000 (115945)%Z (81978)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
