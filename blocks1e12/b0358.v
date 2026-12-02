From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0358 : check 783581 612000000001 614000000000 (-33240)%Z (-20367)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
