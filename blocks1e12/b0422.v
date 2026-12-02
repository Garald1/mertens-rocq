From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0422 : check 861394 740000000001 742000000000 (117404)%Z (104385)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
