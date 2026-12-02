From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0042 : check 202484 40000000001 41000000000 (-25295)%Z (-6163)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
