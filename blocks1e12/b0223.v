From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0223 : check 586515 342000000001 344000000000 (-163999)%Z (-114434)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
