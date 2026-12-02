From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0335 : check 753657 566000000001 568000000000 (-191078)%Z (-161649)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
