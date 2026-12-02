From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0288 : check 688476 472000000001 474000000000 (45174)%Z (7794)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
