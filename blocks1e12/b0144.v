From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0144 : check 431277 184000000001 186000000000 (36212)%Z (66435)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
