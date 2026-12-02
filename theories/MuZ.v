(* MuZ.v — mu_sieve_list restated for lists of Z primes, in terms of prodS, cntS and killed. *)
From Stdlib Require Import ZArith Lia List Znumtheory.
From mathcomp Require Import boot.
From Mertens Require Import Mu Ent.
Import ListNotations.

Set Bullet Behavior "Strict Subproofs".

Lemma muln_mul (a b : nat) : (a * b)%N = Nat.mul a b. Proof. reflexivity. Qed.

(* divisibility *)
Lemma dvd_Z (p n : Z) : (0 < p)%Z -> (0 <= n)%Z ->
  Z.eqb (n mod p) 0 = (Z.to_nat p %| Z.to_nat n).
Proof.
  move=> Hp Hn. apply Bool.eq_iff_eq_true. rewrite Z.eqb_eq. split.
  - move=> H. apply Z.mod_divide in H; [|lia]. case: H => k Hk.
    have Hk0 : (0 <= k)%Z by nia.
    apply/dvdnP. exists (Z.to_nat k). rewrite muln_mul -Z2Nat.inj_mul; lia.
  - move/dvdnP => [k]. rewrite muln_mul => Hk. apply Z.mod_divide; [lia|].
    exists (Z.of_nat k). apply (f_equal Z.of_nat) in Hk. rewrite Nat2Z.inj_mul !Z2Nat.id in Hk; lia.
Qed.

Lemma ltn_Z (a b : nat) : (a < b)%N = Z.ltb (Z.of_nat a) (Z.of_nat b).
Proof. apply Bool.eq_iff_eq_true. rewrite Z.ltb_lt. split; [move/ltP; lia|move=> H; apply/ltP; lia]. Qed.

Lemma leq_Z (a b : nat) : (a <= b)%N = Z.leb (Z.of_nat a) (Z.of_nat b).
Proof. apply Bool.eq_iff_eq_true. rewrite Z.leb_le. split; [move/leP; lia|move=> H; apply/leP; lia]. Qed.

(* primes *)
Lemma prime_Z (p : Z) : (0 <= p)%Z -> Znumtheory.prime p <-> prime (Z.to_nat p).
Proof.
  move=> Hp0. rewrite -prime_alt /Z.prime. split.
  - move=> [H1 H2]. apply/primeP. split; [rewrite ltn_Z Z2Nat.id //; apply Z.ltb_lt; lia|].
    move=> d Hd.
    have Hpos : (0 < Z.to_nat p)%N by rewrite ltn_Z Z2Nat.id //; apply Z.ltb_lt; lia.
    have Hd0 : (0 < d)%N.
    { case: d Hd => [|d] Hd //. rewrite dvd0n in Hd. move/eqP: Hd => Hd. rewrite Hd in Hpos. by []. }
    have Hle : (d <= Z.to_nat p)%N by apply dvdn_leq.
    have HZ : Z.eqb (p mod Z.of_nat d) 0 = true.
    { have Hd0Z : (0 < Z.of_nat d)%Z by move: Hd0; rewrite ltn_Z; move/Z.ltb_lt.
      rewrite dvd_Z; try lia. by rewrite Nat2Z.id. }
    apply Z.eqb_eq, Z.mod_divide in HZ; [|move: Hd0; rewrite ltn_Z; move/Z.ltb_lt; lia].
    move: Hd0 Hle. rewrite ltn_Z leq_Z Z2Nat.id //. move/Z.ltb_lt => Hd0. move/Z.leb_le => Hle.
    apply/orP. case: (Z.eq_dec (Z.of_nat d) 1) => E1.
    + left. apply/eqP. lia.
    + case: (Z.eq_dec (Z.of_nat d) p) => E2.
      * right. apply/eqP. lia.
      * exfalso. apply (H2 (Z.of_nat d)); [lia|exact HZ].
  - move/primeP => [H1 H2]. move: H1. rewrite ltn_Z Z2Nat.id //. move/Z.ltb_lt => H1.
    split; [lia|]. move=> d Hd Hdv.
    have Hdd : (Z.to_nat d %| Z.to_nat p).
    { rewrite -dvd_Z; try lia. apply Z.eqb_eq, Z.mod_divide; [lia|exact Hdv]. }
    move/orP: (H2 _ Hdd) => [/eqP E|/eqP E]; lia.
Qed.

(* In and \in for lists of nat *)
Lemma In_mem (s : seq nat) x : In x s <-> x \in s.
Proof.
  elim: s => [|y s IH] /=; [by split|].
  rewrite in_cons. split.
  - move=> [->|H]; apply/orP; [left; by apply/eqP|right; by apply IH].
  - move/orP => [/eqP ->|H]; [by left|right; by apply IH].
Qed.

Section L.
Variable l : list Z.
Hypothesis Hpos : forall p, In p l -> (0 < p)%Z.
Variable n : Z.
Hypothesis Hn : (0 <= n)%Z.

Let ln := map Z.to_nat l.
Let nn := Z.to_nat n.

Lemma prodS_nat : prodS l n = Z.of_nat (foldr muln 1%N [seq p <- ln | p %| nn]).
Proof.
  rewrite /ln /nn. elim: l Hpos => [|p s IH] Hp /=; [reflexivity|].
  have Hp0 : (0 < p)%Z by apply Hp; left.
  rewrite -(dvd_Z p n Hp0 Hn).
  rewrite IH; try (by move=> q Hq; apply Hp; right).
  case: (Z.eqb (n mod p) 0); [|by rewrite Z.mul_1_l].
  cbn [foldr]. rewrite muln_mul Nat2Z.inj_mul Z2Nat.id; lia.
Qed.

Lemma cntS_nat : cntS l n = Z.of_nat (size [seq p <- ln | p %| nn]).
Proof.
  rewrite /ln /nn. elim: l Hpos => [|p s IH] Hp /=; [reflexivity|].
  have Hp0 : (0 < p)%Z by apply Hp; left.
  rewrite -(dvd_Z p n Hp0 Hn).
  rewrite IH; try (by move=> q Hq; apply Hp; right).
  case: (Z.eqb (n mod p) 0); cbn [size]; lia.
Qed.

Lemma killed_nat : killed l n <-> has (fun p => p ^ 2 %| nn) [seq p <- ln | p %| nn].
Proof.
  rewrite /ln /nn /killed. elim: l Hpos => [|p s IH] Hp /=.
  - split; [by move=> [q []]|by []].
  - have Hp0 : (0 < p)%Z by apply Hp; left.
    have IH' := IH (fun q Hq => Hp q (or_intror Hq)).
    have Hsq' : (Z.to_nat p ^ 2 %| Z.to_nat n) = Z.eqb (n mod (p * p)) 0.
    { rewrite (dvd_Z (p * p) n ltac:(lia) Hn) Z2Nat.inj_mul; try lia. by rewrite expnS expn1. }
    have Himp : Z.eqb (n mod (p * p)) 0 = true -> Z.eqb (n mod p) 0 = true.
    { move/Z.eqb_eq/Z.mod_divide => H. apply Z.eqb_eq, Z.mod_divide; [lia|].
      apply (Z.divide_trans _ (p * p)); [exists p; ring|apply H; lia]. }
    rewrite -(dvd_Z p n Hp0 Hn).
    split.
    + move=> [q [[<-|Hq] Hd]].
      * have E : Z.eqb (n mod (p * p)) 0 = true by apply Z.eqb_eq.
        rewrite (Himp E) /= Hsq' E. by [].
      * have Hr : has (fun p0 => p0 ^ 2 %| Z.to_nat n) [seq p0 <- [seq Z.to_nat i | i <- s] | p0 %| Z.to_nat n]
          by apply IH'; exists q.
        case: (Z.eqb (n mod p) 0) => /=; [rewrite Hr orbT|]; by [].
    + case E1 : (Z.eqb (n mod p) 0) => /=.
      * rewrite Hsq'. case/orP => [E|H].
        -- exists p. split; [by left|by apply Z.eqb_eq].
        -- apply IH' in H. case: H => q [Hq Hd]. exists q. split; [by right|exact Hd].
      * move=> H. apply IH' in H. case: H => q [Hq Hd]. exists q. split; [by right|exact Hd].
Qed.

End L.

Lemma sgn_mod (c : nat) : sgn c = if Z.eqb (Z.of_nat c mod 2) 1 then (-1)%Z else 1%Z.
Proof.
  rewrite /sgn. elim: c => [|c IH]; [reflexivity|].
  change (odd c.+1) with (~~ odd c).
  rewrite Nat2Z.inj_succ -Z.add_1_r Z.add_mod; try lia.
  case: (odd c) IH => IH /=.
  - have E : (Z.of_nat c mod 2 = 1)%Z by (case: (Z.eqb_spec (Z.of_nat c mod 2) 1) IH => //).
    rewrite E. reflexivity.
  - have E : (Z.of_nat c mod 2 = 0)%Z.
    { case: (Z.eqb_spec (Z.of_nat c mod 2) 1) IH => // H _.
      pose proof (Z.mod_pos_bound (Z.of_nat c) 2 ltac:(lia)). lia. }
    rewrite E. reflexivity.
Qed.

Lemma uniq_map_Z (l : list Z) : NoDup l -> (forall p, In p l -> (0 <= p)%Z) -> uniq (map Z.to_nat l).
Proof.
  elim: l => [|p s IH] Hnd Hp //=.
  inversion Hnd as [|? ? Hni Hnd']; subst.
  apply/andP. split; [|apply IH; [exact Hnd'|move=> q Hq; apply Hp; right; exact Hq]].
  apply/negP => /In_mem /in_map_iff [q [E Hq]].
  apply Hni. have Hq0 : (0 <= q)%Z by apply Hp; right.
  have Hp0 : (0 <= p)%Z by apply Hp; left.
  have : p = q by apply Z2Nat.inj. by move=> ->.
Qed.

(* the main bridge *)
Theorem mu_Z (B : Z) (l : list Z) (n : Z) : (0 < n)%Z -> (n < (B + 1) * (B + 1))%Z -> (0 <= B)%Z ->
  NoDup l -> (forall p, In p l <-> Znumtheory.prime p /\ (p <= B)%Z) ->
  (killed l n -> mu (Z.to_nat n) = 0%Z) /\
  (~ killed l n -> mu (Z.to_nat n) =
     let c := (if Z.eqb (cntS l n mod 2) 1 then (-1)%Z else 1%Z) in
     if Z.eqb (prodS l n) n then c else (- c)%Z).
Proof.
  move=> Hn HnB HB Hnd Hl.
  have Hpos : forall p, In p l -> (0 < p)%Z.
  { move=> p /Hl [Hp _]. pose proof (prime_ge_2 p Hp). lia. }
  have Hn0 : (0 <= n)%Z by lia.
  have Hmem : forall p, (p \in map Z.to_nat l) = prime p && (p <= Z.to_nat B)%N.
  { move=> p. apply/idP/idP.
    - move/In_mem/in_map_iff => [q [E Hq]]. have [Hqp HqB] := proj1 (Hl q) Hq.
      have Hq0 : (0 <= q)%Z by pose proof (prime_ge_2 q Hqp); lia.
      rewrite -E. apply/andP. split; [by apply prime_Z|].
      rewrite leq_Z !Z2Nat.id //. by apply Z.leb_le.
    - move/andP => [Hp HpB]. apply/In_mem/in_map_iff. exists (Z.of_nat p). split; [by rewrite Nat2Z.id|].
      apply Hl. split.
      + apply prime_Z; [lia|]. by rewrite Nat2Z.id.
      + move: HpB. rewrite leq_Z Z2Nat.id //. by move/Z.leb_le. }
  have Hu := uniq_map_Z l Hnd (fun p Hp => Z.lt_le_incl _ _ (Hpos p Hp)).
  have H0 : (0 < Z.to_nat n)%N by rewrite ltn_Z Z2Nat.id //; apply Z.ltb_lt.
  have H1 : (Z.to_nat n < (Z.to_nat B).+1 ^ 2)%N.
  { rewrite expnS expn1 muln_mul ltn_Z Nat2Z.inj_mul Nat2Z.inj_succ Z2Nat.id //.
    apply Z.ltb_lt. lia. }
  have Hmu := mu_sieve_list H0 H1 Hu Hmem.
  split.
  - move=> /(killed_nat l Hpos n Hn0) Hk. by rewrite Hmu Hk.
  - move=> Hk. have Hk' : ~~ has (fun p => p ^ 2 %| Z.to_nat n)
        [seq p <- map Z.to_nat l | p %| Z.to_nat n].
    { apply/negP => H. apply Hk. by apply (killed_nat l Hpos n Hn0). }
    rewrite Hmu (negbTE Hk') /=.
    rewrite (prodS_nat l Hpos n Hn0) (cntS_nat l Hpos n Hn0) -sgn_mod.
    set P := foldr muln 1%N _. set c := size _.
    have E : Z.eqb (Z.of_nat P) n = (P == Z.to_nat n).
    { apply Bool.eq_iff_eq_true. rewrite Z.eqb_eq. split.
      - move=> E. apply/eqP. by rewrite -E Nat2Z.id.
      - move/eqP => ->. by rewrite Z2Nat.id. }
    by rewrite E.
Qed.
