From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0038 : check 192353 36000000001 37000000000 (-41870)%Z (-46710)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
