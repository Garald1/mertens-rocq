From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0476 : check 921954 848000000001 850000000000 (-208839)%Z (-162621)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
