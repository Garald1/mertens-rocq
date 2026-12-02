From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0471 : check 916515 838000000001 840000000000 (-176492)%Z (-191222)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
