From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0182 : check 511859 260000000001 262000000000 (100460)%Z (99515)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
