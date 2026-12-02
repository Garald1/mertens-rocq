From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0039 : check 194935 37000000001 38000000000 (-46710)%Z (-74923)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
