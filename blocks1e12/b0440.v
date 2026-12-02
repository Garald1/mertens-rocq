From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0440 : check 882043 776000000001 778000000000 (-219950)%Z (-244112)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
