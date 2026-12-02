From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0517 : check 965401 930000000001 932000000000 (47654)%Z (29410)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
