From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0534 : check 982852 964000000001 966000000000 (-82897)%Z (-43392)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
