From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0430 : check 870631 756000000001 758000000000 (-96724)%Z (-107676)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
