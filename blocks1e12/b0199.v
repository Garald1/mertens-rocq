From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0199 : check 544058 294000000001 296000000000 (117502)%Z (166946)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
