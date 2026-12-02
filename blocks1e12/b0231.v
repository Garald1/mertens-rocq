From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0231 : check 600000 358000000001 360000000000 (-41995)%Z (-86670)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
