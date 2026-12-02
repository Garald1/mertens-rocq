From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0361 : check 787400 618000000001 620000000000 (-2357)%Z (29927)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
