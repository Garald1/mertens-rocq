From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0511 : check 959166 918000000001 920000000000 (68406)%Z (21693)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
