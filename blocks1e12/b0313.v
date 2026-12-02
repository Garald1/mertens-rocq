From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0313 : check 723878 522000000001 524000000000 (-33874)%Z (6225)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
