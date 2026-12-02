From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0145 : check 433589 186000000001 188000000000 (66435)%Z (56336)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
