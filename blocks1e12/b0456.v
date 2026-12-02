From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0456 : check 900000 808000000001 810000000000 (-239568)%Z (-208086)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
