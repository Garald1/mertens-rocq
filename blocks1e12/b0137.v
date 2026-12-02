From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0137 : check 414728 170000000001 172000000000 (69867)%Z (53145)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
