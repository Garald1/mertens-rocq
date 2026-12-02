From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0165 : check 477493 226000000001 228000000000 (-64723)%Z (-75258)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
