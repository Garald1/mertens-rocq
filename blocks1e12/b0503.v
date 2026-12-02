From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0503 : check 950789 902000000001 904000000000 (24616)%Z (18282)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
