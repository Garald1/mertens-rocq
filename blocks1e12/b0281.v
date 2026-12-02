From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0281 : check 678232 458000000001 460000000000 (-10245)%Z (-89232)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
