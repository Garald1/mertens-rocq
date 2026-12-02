From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0346 : check 768114 588000000001 590000000000 (-42339)%Z (-90546)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
