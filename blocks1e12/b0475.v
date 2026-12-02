From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0475 : check 920869 846000000001 848000000000 (-193735)%Z (-208839)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
