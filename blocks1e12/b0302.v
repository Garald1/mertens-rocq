From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0302 : check 708519 500000000001 502000000000 (56804)%Z (27056)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
