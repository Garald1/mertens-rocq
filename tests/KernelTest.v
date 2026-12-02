From Stdlib Require Import ZArith Uint63 PArray.
From Mertens Require Import Kernel.
Open Scope bool_scope.
Open Scope uint63_scope.

(* OFF + M(b) - M(a-1), computed by the kernel (0 on failure) *)
Definition D (B a b : int) : Z := (to_Z (run B a b OFF) - to_Z OFF)%Z.

Eval vm_compute in (fst (primes5 100), (snd (primes5 100)).[0], (snd (primes5 100)).[21],
                    (snd (primes5 100)).[22]).
Eval vm_compute in (pattern.[1], pattern.[2], pattern.[6], pattern.[30], pattern.[4], pattern.[180179],
                    pattern.[180181], pattern.[1441439]).
Eval vm_compute in (D 13 1 1, D 13 1 3, D 13 1 100, D 31 1 1000).
Eval vm_compute in (check 13 1 1 0 1, check 13 1 3 0 (-1), check 31 1 1000 0 2, check 31 1 1000 0 3).
Time Eval vm_compute in check 316 1 100000 0 (-48).
