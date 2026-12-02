From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0470 : check 915423 836000000001 838000000000 (-215503)%Z (-176492)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
