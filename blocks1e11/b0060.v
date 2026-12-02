From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0060 : check 242899 58000000001 59000000000 (-34825)%Z (-23762)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
