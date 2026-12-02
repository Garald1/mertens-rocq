From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0138 : check 417133 172000000001 174000000000 (53145)%Z (26758)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
