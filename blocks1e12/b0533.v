From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0533 : check 981835 962000000001 964000000000 (-57789)%Z (-82897)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
