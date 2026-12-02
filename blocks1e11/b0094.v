From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0094 : check 304959 92000000001 93000000000 (-6349)%Z (-41220)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
