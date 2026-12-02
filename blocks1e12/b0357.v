From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0357 : check 782304 610000000001 612000000000 (-32466)%Z (-33240)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
