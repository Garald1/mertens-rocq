From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0201 : check 547722 298000000001 300000000000 (189313)%Z (133609)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
