From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0196 : check 538516 288000000001 290000000000 (87264)%Z (80652)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
