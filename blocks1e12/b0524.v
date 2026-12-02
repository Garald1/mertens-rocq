From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0524 : check 972625 944000000001 946000000000 (-46632)%Z (-34998)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
