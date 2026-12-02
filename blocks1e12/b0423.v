From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0423 : check 862554 742000000001 744000000000 (104385)%Z (40646)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
