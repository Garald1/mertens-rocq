From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0331 : check 748331 558000000001 560000000000 (-156867)%Z (-172601)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
