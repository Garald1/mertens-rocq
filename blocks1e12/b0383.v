From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0383 : check 814861 662000000001 664000000000 (288517)%Z (294091)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
