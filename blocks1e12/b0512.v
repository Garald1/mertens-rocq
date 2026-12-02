From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0512 : check 960208 920000000001 922000000000 (21693)%Z (26859)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
