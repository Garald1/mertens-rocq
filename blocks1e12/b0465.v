From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0465 : check 909945 826000000001 828000000000 (-224750)%Z (-215457)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
