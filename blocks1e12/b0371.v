From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0371 : check 800000 638000000001 640000000000 (43160)%Z (104431)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
