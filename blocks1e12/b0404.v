From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0404 : check 840238 704000000001 706000000000 (106471)%Z (144530)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
