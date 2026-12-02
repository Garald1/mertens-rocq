From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0424 : check 863712 744000000001 746000000000 (40646)%Z (7652)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
