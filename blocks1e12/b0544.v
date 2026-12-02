From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0544 : check 992975 984000000001 986000000000 (59309)%Z (16013)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
