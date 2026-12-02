From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0221 : check 583095 338000000001 340000000000 (-214745)%Z (-213689)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
