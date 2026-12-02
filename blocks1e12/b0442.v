From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0442 : check 884307 780000000001 782000000000 (-246565)%Z (-221835)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
