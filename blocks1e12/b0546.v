From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0546 : check 994987 988000000001 990000000000 (47426)%Z (73451)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
