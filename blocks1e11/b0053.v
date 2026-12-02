From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0053 : check 228035 51000000001 52000000000 (13368)%Z (-19220)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
