From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0545 : check 993981 986000000001 988000000000 (16013)%Z (47426)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
