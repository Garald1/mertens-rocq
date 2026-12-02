From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0063 : check 248997 61000000001 62000000000 (-47342)%Z (-26842)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
