From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0413 : check 850881 722000000001 724000000000 (311121)%Z (256755)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
