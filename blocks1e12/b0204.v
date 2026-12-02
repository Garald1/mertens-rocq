From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0204 : check 553172 304000000001 306000000000 (102173)%Z (70034)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
