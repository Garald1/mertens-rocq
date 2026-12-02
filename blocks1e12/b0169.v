From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0169 : check 485798 234000000001 236000000000 (819)%Z (-63759)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
