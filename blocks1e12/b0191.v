From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0191 : check 529150 278000000001 280000000000 (75129)%Z (66106)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
