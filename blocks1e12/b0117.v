From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0117 : check 363318 130000000001 132000000000 (-101157)%Z (-96802)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
