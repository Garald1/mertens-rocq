From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0002 : check 54772 2000000001 3000000000 (6556)%Z (7452)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
