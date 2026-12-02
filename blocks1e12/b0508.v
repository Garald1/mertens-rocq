From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0508 : check 956033 912000000001 914000000000 (98811)%Z (106859)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
