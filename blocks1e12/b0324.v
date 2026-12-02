From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0324 : check 738918 544000000001 546000000000 (-152666)%Z (-149308)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
