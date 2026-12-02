From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0175 : check 497995 246000000001 248000000000 (-67648)%Z (21791)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
