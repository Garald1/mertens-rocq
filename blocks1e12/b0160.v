From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0160 : check 466904 216000000001 218000000000 (-142806)%Z (-167001)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
