From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0301 : check 707106 498000000001 500000000000 (32188)%Z (56804)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
