From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0069 : check 260768 67000000001 68000000000 (25594)%Z (42058)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
