From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0050 : check 221359 48000000001 49000000000 (51415)%Z (57201)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
