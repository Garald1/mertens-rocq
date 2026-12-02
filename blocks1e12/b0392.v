From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0392 : check 825832 680000000001 682000000000 (157974)%Z (203178)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
