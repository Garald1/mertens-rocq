From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0166 : check 479583 228000000001 230000000000 (-75258)%Z (10032)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
