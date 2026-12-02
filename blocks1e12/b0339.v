From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0339 : check 758946 574000000001 576000000000 (-135486)%Z (-160736)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
