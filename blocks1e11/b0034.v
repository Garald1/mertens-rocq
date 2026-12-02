From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0034 : check 181659 32000000001 33000000000 (13399)%Z (1257)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
