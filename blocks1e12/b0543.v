From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0543 : check 991967 982000000001 984000000000 (38971)%Z (59309)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
