From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0323 : check 737563 542000000001 544000000000 (-120618)%Z (-152666)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
