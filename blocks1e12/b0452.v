From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0452 : check 895544 800000000001 802000000000 (-268434)%Z (-262611)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
