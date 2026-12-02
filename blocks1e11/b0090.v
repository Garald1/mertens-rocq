From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0090 : check 298328 88000000001 89000000000 (-5126)%Z (-22027)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
