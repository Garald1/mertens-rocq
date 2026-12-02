From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0095 : check 306594 93000000001 94000000000 (-41220)%Z (-52475)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
