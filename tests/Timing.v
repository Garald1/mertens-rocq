From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.
Definition D (B a b : int) : Z := (to_Z (run B a b OFF) - to_Z OFF)%Z.
Time Eval vm_compute in D 316227 99990000001 100000000000.
Time Eval vm_compute in D 1000000 999990000001 1000000000000.
