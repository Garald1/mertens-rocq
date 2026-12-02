From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0388 : check 820975 672000000001 674000000000 (222129)%Z (197569)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
