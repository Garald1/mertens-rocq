From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0481 : check 927361 858000000001 860000000000 (-78941)%Z (-116418)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
