From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0455 : check 898888 806000000001 808000000000 (-206332)%Z (-239568)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
