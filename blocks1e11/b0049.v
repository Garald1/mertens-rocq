From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0049 : check 219089 47000000001 48000000000 (29944)%Z (51415)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
