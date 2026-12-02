From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0351 : check 774596 598000000001 600000000000 (-19217)%Z (-43099)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
