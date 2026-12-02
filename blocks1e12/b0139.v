From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0139 : check 419523 174000000001 176000000000 (26758)%Z (-3522)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
