From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0052 : check 225831 50000000001 51000000000 (54591)%Z (13368)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
