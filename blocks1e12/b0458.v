From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0458 : check 902219 812000000001 814000000000 (-215035)%Z (-188735)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
