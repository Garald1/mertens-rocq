From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0359 : check 784856 614000000001 616000000000 (-20367)%Z (-15234)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
