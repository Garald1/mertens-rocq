From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0266 : check 655743 428000000001 430000000000 (35514)%Z (58575)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
