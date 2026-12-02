From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0068 : check 258843 66000000001 67000000000 (40733)%Z (25594)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
