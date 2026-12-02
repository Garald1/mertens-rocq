From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0434 : check 875214 764000000001 766000000000 (-95138)%Z (-136917)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
