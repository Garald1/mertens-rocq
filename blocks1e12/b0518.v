From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0518 : check 966436 932000000001 934000000000 (29410)%Z (2700)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
