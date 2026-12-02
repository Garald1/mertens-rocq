From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0469 : check 914330 834000000001 836000000000 (-200468)%Z (-215503)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
