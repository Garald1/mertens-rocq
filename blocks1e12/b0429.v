From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0429 : check 869482 754000000001 756000000000 (-87927)%Z (-96724)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
