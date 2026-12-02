From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0406 : check 842614 708000000001 710000000000 (207287)%Z (158560)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
