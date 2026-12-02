From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0299 : check 704272 494000000001 496000000000 (67872)%Z (23765)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
