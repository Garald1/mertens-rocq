From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0141 : check 424264 178000000001 180000000000 (21204)%Z (15718)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
