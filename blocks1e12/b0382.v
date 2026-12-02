From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0382 : check 813633 660000000001 662000000000 (303161)%Z (288517)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
