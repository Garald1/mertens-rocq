From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0073 : check 268328 71000000001 72000000000 (19622)%Z (55659)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
