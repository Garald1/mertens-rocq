From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0147 : check 438178 190000000001 192000000000 (76015)%Z (69201)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
