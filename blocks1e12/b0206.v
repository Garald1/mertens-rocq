From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0206 : check 556776 308000000001 310000000000 (54616)%Z (61938)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
