From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0417 : check 855569 730000000001 732000000000 (162620)%Z (135760)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
