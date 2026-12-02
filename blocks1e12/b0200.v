From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0200 : check 545893 296000000001 298000000000 (166946)%Z (189313)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
