From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0453 : check 896660 802000000001 804000000000 (-262611)%Z (-217561)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
