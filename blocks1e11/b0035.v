From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0035 : check 184390 33000000001 34000000000 (1257)%Z (28281)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
