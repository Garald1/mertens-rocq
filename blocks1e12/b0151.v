From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0151 : check 447213 198000000001 200000000000 (20178)%Z (-19075)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
