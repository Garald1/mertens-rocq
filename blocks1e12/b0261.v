From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0261 : check 648074 418000000001 420000000000 (133313)%Z (110674)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
