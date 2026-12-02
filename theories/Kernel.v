(* Kernel.v — the computation, definitions only. Frozen at milestone M0 (read-only after that).

   check B a b m0 m1 = true means: the preconditions below hold, and, starting from M(a-1) = m0,
   the sieve computes M(n) for a <= n <= b, every bound holds at every such n, and M(b) = m1:
     sharp:  n >= 33                    -> 7766842813 * M(n)^2 <= 2528681796 * n
     vS:     201 <= n <= 7725038628     -> 4 * M(n)^2 <= n
   Preconditions tested by check itself: 13 <= B <= 2*10^6, 1 <= a <= b <= 10^13,
   b < (B+1)^2, |m0|, |m1| <= 2^39.

   Sieve: segments [s, s+L) with s a multiple of W = 180180 = 4*9*5*7*11*13 and L = K*W.
   Entry of n = s + j: starts as the pattern pat[j] = 2*P0 + s0 (P0 the product of the primes in
   {2,...,13} dividing n, s0 the parity of their number), or 0 if 4 | n or 9 | n. Then for every
   prime 17 <= p <= B and p | n: e -> p*(e - e%2) + (1 - e%2), i.e. 2P+s -> 2(pP) + (1-s), which
   keeps {0,1} (killed) inside {0,1}; and for every prime 5 <= p <= B with p^2 | n: e -> 0.
   For 1 <= n < (B+1)^2, a final entry 2P+s >= 2 gives mu(n) = (-1)^s if P = n and -(-1)^s
   otherwise (n/P is then a prime > B); an entry < 2 gives mu(n) = 0.

   Loops: iter d f j w stop x, with w = step * 2^d, applies f at j, j+step, ... below stop (at
   most 2^d of them), by recursion on the depth d (halving w), so no unary counters are built.
   loop d di f j step stop x := iter d f j (step << di) stop x, with di = d as an int. Written from scratch (the
   prototype rocq/MertensVMFast.v of the handover was not available). *)

From Stdlib Require Import ZArith Uint63 PArray.

Open Scope uint63_scope.

(* ---------- loop combinator ---------- *)

Fixpoint iter {A : Type} (d : nat) (f : int -> A -> A) (j w stop : int) (x : A) : A :=
  if j <? stop then
    match d with
    | O => f j x
    | S d' => let h := w >> 1 in iter d' f (j + h) h stop (iter d' f j h stop x)
    end
  else x.

Definition loop {A : Type} (d : nat) (di : int) (f : int -> A -> A) (j step stop : int) (x : A) : A :=
  iter d f j (step << di) stop x.

(* ---------- constants ---------- *)

Definition W : int := 180180.
Definition K : int := 8.
Definition L : int := 1441440.        (* K * W; L < PArray.max_length *)
Definition OFF : int := 1099511627776.   (* 2^40 *)
Definition LIM : int := 4194304.         (* 2^22: |M| below this, else a bound fails *)
Definition C18 : int := 85346.           (* floor (2528681796 * 2^18 / 7766842813) *)
Definition VSHI : int := 7725038628.

(* ---------- primes in [5, B] (Eratosthenes) ---------- *)

(* comp.[i] = 1 marks i as composite *)
Definition mark (i : int) (c : array int) : array int := c.[i <- 1].

Definition sieve_step (B : int) (i : int) (c : array int) : array int :=
  if (c.[i] =? 0) && (i * i <=? B) then loop 22 22 mark (i * i) i (B + 1) c else c.

Definition composites (B : int) : array int :=
  loop 22 22 (sieve_step B) 2 1 (B + 1) (make (B + 1) 0).

Definition collect (c : array int) (i : int) (st : int * array int) : int * array int :=
  let (k, ps) := st in if c.[i] =? 0 then (k + 1, ps.[k <- i]) else (k, ps).

(* (number of primes in [5,B], array of them in increasing order) *)
Definition primes5 (B : int) : int * array int :=
  let c := composites B in loop 22 22 (collect c) 5 1 (B + 1) (0, make (B + 1) 0).

(* ---------- the pattern modulo W, repeated K times ---------- *)

Definition pf (p j : int) (e : int) : int :=
  if j mod p =? 0 then p * (e - (e land 1)) + (1 - (e land 1)) else e.

Definition pat_entry (j : int) : int :=
  if (j mod 4 =? 0) || (j mod 9 =? 0) then 0
  else pf 13 j (pf 11 j (pf 7 j (pf 5 j (pf 3 j (pf 2 j 2))))).

Definition pat_set (j : int) (a : array int) : array int := a.[j <- pat_entry j].

Definition pattern : array int := loop 23 23 pat_set 0 1 L (make L 0).

(* ---------- one segment ---------- *)

Definition upd (p : int) (j : int) (a : array int) : array int :=
  let e := a.[j] in a.[j <- p * (e - (e land 1)) + (1 - (e land 1))].

Definition kill (j : int) (a : array int) : array int := a.[j <- 0].

(* first offset o >= 0 with q | s + o *)
Definition first (s q : int) : int := (q - s mod q) mod q.

Definition sieve_prime (ps : array int) (s : int) (k : int) (a : array int) : array int :=
  let p := ps.[k] in
  let q := p * p in
  let a := if 17 <=? p then loop 23 23 (upd p) (first s p) p L a else a in
  loop 20 20 kill (first s q) q L a.

(* the entries of [s, s + L) *)
Definition segment (np : int) (ps : array int) (s : int) : array int :=
  loop 20 20 (sieve_prime ps s) 0 1 np (copy pattern).

(* mu of n from its entry, as +1, -1 or 0 *)
Definition step_M (n e Mo : int) : int :=
  if e <? 2 then Mo
  else if Bool.eqb ((e >> 1) =? n) ((e land 1) =? 1) then Mo - 1 else Mo + 1.

Definition absM (Mo : int) : int := if OFF <=? Mo then Mo - OFF else OFF - Mo.

Definition sharp_ok (n am : int) : bool :=
  (n <? 33) ||
  ((am <? LIM) &&
   ((am * am * 262144 <=? n * C18) ||
    Z.leb (7766842813 * (to_Z am * to_Z am))%Z (2528681796 * to_Z n)%Z)).

Definition vs_ok (n am : int) : bool :=
  (n <? 201) || (VSHI <? n) || ((am <? LIM) && (4 * am * am <=? n)).

(* one integer: Mo = M(n-1) + OFF, or 0 after a failure *)
Definition scan1 (a : array int) (s : int) (j : int) (Mo : int) : int :=
  if Mo =? 0 then 0 else
  let n := s + j in
  let Mo' := step_M n a.[j] Mo in
  let am := absM Mo' in
  if sharp_ok n am && vs_ok n am then Mo' else 0.

Definition seg_run (np : int) (ps : array int) (lo hi : int) (s : int) (Mo : int) : int :=
  if Mo =? 0 then 0 else
  let a := segment np ps s in
  let j0 := if s <? lo then lo - s else 0 in
  let j1 := if hi - s <? L then hi - s + 1 else L in
  loop 23 23 (scan1 a s) j0 1 j1 Mo.

(* ---------- the check ---------- *)

Definition Zpre (B a b : int) (m0 m1 : Z) : bool :=
  (13 <=? B) && (B <=? 2000000) && (1 <=? a) && (a <=? b) && (b <=? 10000000000000) &&
  (b <? (B + 1) * (B + 1)) &&
  (Z.leb (- 549755813888) m0 && Z.leb m0 549755813888 &&
   Z.leb (- 549755813888) m1 && Z.leb m1 549755813888)%Z.

Definition run (B a b : int) (Mo : int) : int :=
  let (np, ps) := primes5 B in
  loop 30 30 (seg_run np ps a b) (a - a mod W) L (b + 1) Mo.

Definition check (B a b : int) (m0 m1 : Z) : bool :=
  Zpre B a b m0 m1 &&
  let Mo := run B a b (of_Z (m0 + to_Z OFF)) in
  negb (Mo =? 0) && (Mo =? of_Z (m1 + to_Z OFF)).
