From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0405 : check 841427 706000000001 708000000000 (144530)%Z (207287)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
