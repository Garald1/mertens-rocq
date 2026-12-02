From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0180 : check 507937 256000000001 258000000000 (40528)%Z (73515)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
