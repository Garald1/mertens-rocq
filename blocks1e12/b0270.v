From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0270 : check 661815 436000000001 438000000000 (14578)%Z (1219)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
