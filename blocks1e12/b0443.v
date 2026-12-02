From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0443 : check 885437 782000000001 784000000000 (-221835)%Z (-199441)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
