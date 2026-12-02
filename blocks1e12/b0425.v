From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0425 : check 864869 746000000001 748000000000 (7652)%Z (-48242)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
