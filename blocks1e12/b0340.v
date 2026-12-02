From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0340 : check 760263 576000000001 578000000000 (-160736)%Z (-184406)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
