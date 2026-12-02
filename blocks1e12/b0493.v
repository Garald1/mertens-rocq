From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0493 : check 940212 882000000001 884000000000 (-62166)%Z (906)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
