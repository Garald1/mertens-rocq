From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0071 : check 264575 69000000001 70000000000 (35653)%Z (7917)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
