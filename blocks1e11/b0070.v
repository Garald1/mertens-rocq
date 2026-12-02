From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0070 : check 262678 68000000001 69000000000 (42058)%Z (35653)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
