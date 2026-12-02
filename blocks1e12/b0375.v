From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0375 : check 804984 646000000001 648000000000 (118652)%Z (188959)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
