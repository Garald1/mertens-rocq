From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0415 : check 853229 726000000001 728000000000 (207756)%Z (163438)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
