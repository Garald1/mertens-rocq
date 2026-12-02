From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0352 : check 775886 600000000001 602000000000 (-43099)%Z (-60751)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
