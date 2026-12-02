From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0435 : check 876356 766000000001 768000000000 (-136917)%Z (-210869)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
