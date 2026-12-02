From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0466 : check 911043 828000000001 830000000000 (-215457)%Z (-194480)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
