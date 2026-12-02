From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0097 : check 309838 95000000001 96000000000 (-74235)%Z (-55573)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
