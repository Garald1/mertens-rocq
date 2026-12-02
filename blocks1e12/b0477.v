From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0477 : check 923038 850000000001 852000000000 (-162621)%Z (-165120)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
