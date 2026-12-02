From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0521 : check 969535 938000000001 940000000000 (58575)%Z (-16530)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
