From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0277 : check 672309 450000000001 452000000000 (50002)%Z (-611)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
