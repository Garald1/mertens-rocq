From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0226 : check 591607 348000000001 350000000000 (-103779)%Z (-116768)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
