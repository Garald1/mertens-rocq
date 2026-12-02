From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0205 : check 554977 306000000001 308000000000 (70034)%Z (54616)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
