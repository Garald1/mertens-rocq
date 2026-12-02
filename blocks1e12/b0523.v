From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0523 : check 971596 942000000001 944000000000 (1811)%Z (-46632)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
