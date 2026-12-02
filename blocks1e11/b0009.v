From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0009 : check 89442 7766842814 8000000000 (50286)%Z (20001)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
