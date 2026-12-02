From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0195 : check 536656 286000000001 288000000000 (43930)%Z (87264)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
