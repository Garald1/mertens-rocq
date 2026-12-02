From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0362 : check 788669 620000000001 622000000000 (29927)%Z (69593)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
