From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0271 : check 663324 438000000001 440000000000 (1219)%Z (-10715)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
