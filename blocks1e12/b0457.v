From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0457 : check 901110 810000000001 812000000000 (-208086)%Z (-215035)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
