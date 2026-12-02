From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0416 : check 854400 728000000001 730000000000 (163438)%Z (162620)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
