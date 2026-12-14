import AtlasLean.Audit57
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Proposition de raccordement au lemme 5.7, pour X entier.
   Le seuil K est libre dans les définitions pour permettre les petits témoins.
   La borne ne l'estime qu'au seuil exact du papier. -/

namespace Atlas.Paper57

open Atlas.LucasWieferich

def InBox (X : ℕ) (x : ℤ × ℤ) : Prop :=
  0 < x.1 ∧ 1 < x.2 ∧ x.2 ≤ (X : ℤ) ∧ x.1 ^ 2 < 4 * x.2 ∧ IsCoprime x.1 x.2

def First (p : ℕ) (P Q : ℤ) (t : ℕ) : Prop :=
  0 < t ∧ (p : ℤ) ∣ U P Q t ∧
    ∀ n : ℕ, 0 < n → n < t → ¬ (p : ℤ) ∣ U P Q n

theorem first_iff (p : ℕ) (P Q : ℤ) (t : ℕ) :
    First p P Q t ↔ IsRank (P : ZMod p) (Q : ZMod p) t := by
  unfold First IsRank
  simp only [dvd_U_iff]

theorem first_unique {p : ℕ} (hp : p.Prime) (P Q : ℤ) (hQ : ¬ (p : ℤ) ∣ Q) :
    ∃! t, First p P Q t := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : (Q : ZMod p) ≠ 0 :=
    fun h => hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mp h)
  obtain ⟨t, ht⟩ := exists_rank (P : ZMod p) (Q : ZMod p) hn
  have h := (first_iff p P Q t).mpr ht
  refine ⟨t, h, ?_⟩
  intro u hu
  rcases lt_trichotomy u t with hlt | heq | hgt
  · exact (h.2.2 u hu.1 hlt hu.2.1).elim
  · exact heq
  · exact (hu.2.2 t h.1 hgt h.2.1).elim

-- Si Q divisait U_{n+2}, Bézout le ferait redescendre à U_{n+1}.
theorem not_dvd_U_succ (P Q : ℤ) (hQ : 1 < Q) (hc : IsCoprime P Q) (n : ℕ) :
    ¬ Q ∣ U P Q (n + 1) := by
  obtain ⟨a, b, hab⟩ := hc
  induction n with
  | zero =>
    change ¬ Q ∣ (1 : ℤ)
    intro h
    exact (not_le_of_gt hQ) (Int.le_of_dvd (by decide : (0 : ℤ) < 1) h)
  | succ n ih =>
    intro h
    obtain ⟨z, hz⟩ := h
    change U P Q (n + 2) = Q * z at hz
    rw [U_add_two] at hz
    have hm : P * U P Q (n + 1) = Q * (z + U P Q n) := by
      rw [mul_add, ← hz]
      ring
    apply ih
    refine ⟨a * (z + U P Q n) + b * U P Q (n + 1), ?_⟩
    calc U P Q (n + 1)
        = (a * P + b * Q) * U P Q (n + 1) := by rw [hab, one_mul]
      _ = a * (P * U P Q (n + 1)) + b * Q * U P Q (n + 1) := by ring
      _ = _ := by rw [hm]; ring

theorem val_iff {p : ℕ} (hp : p.Prime) (K : ℕ) (P Q : ℤ)
    (hQ : 1 < Q) (hc : IsCoprime P Q) (t : ℕ) (ht : 0 < t) :
    K ≤ padicValInt p (U P Q t) ↔ (p : ℤ) ^ K ∣ U P Q t := by
  have hn : U P Q t ≠ 0 := by
    cases t with
    | zero => omega
    | succ n =>
      intro e
      exact not_dvd_U_succ P Q hQ hc n (by rw [e]; exact dvd_zero Q)
  rw [padicValInt_dvd_iff_of_ne_one hp.ne_one, or_iff_right hn]

def Eligible (X p K : ℕ) (x : ℤ × ℤ) : Prop :=
  InBox X x ∧ p ≠ 2 ∧ (¬ (p : ℤ) ∣ x.2) ∧ (¬ (p : ℤ) ∣ x.1 ^ 2 - 4 * x.2) ∧
  ∃ t, First p x.1 x.2 t ∧ K ≤ padicValInt p (U x.1 x.2 t)

noncomputable def paperSet (X p K : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (1 : ℤ) (4 * (X : ℤ))).product
    (Finset.Icc (2 : ℤ) (X : ℤ))).filter (Eligible X p K)

-- La direction réciproque prouve que le rectangle de recherche n'omet aucune ligne.
theorem mem_paperSet (X p K : ℕ) (x : ℤ × ℤ) :
    x ∈ paperSet X p K ↔ Eligible X p K x := by
  classical
  unfold paperSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨hP, hQ, hX, hD, _⟩ := h.1
  have hle : x.1 ≤ x.1 ^ 2 := by
    nlinarith [mul_nonneg (le_of_lt hP) (show 0 ≤ x.1 - 1 by omega)]
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, hX⟩⟩

def threshold (k : ℕ) := 5 * (k + 1) * 4 ^ k

def coeff (k m : ℕ) : ℕ :=
  2 ^ (k * m) * ((m ^ (m * 2 ^ m)) ^ (2 * k) * (2 ^ k * (k ^ k + k.factorial)) ^ m *
    (6 * 2 ^ (2 ^ k)) ^ (m * k))

theorem paperBound (k m X p : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hX : 2 ≤ X) (hp : p.Prime) (hXp : X < p ^ 4) :
    (paperSet X p (threshold k)).card ^ (k * m) ≤
      coeff k m * X ^ (k * (k + 1)) * (p + 1) ^ m := by
  let T := paperSet X p (threshold k)
  have he : ∀ x ∈ T, Eligible X p (threshold k) x :=
    fun x hx => (mem_paperSet X p (threshold k) x).mp hx
  by_cases hp2 : p = 2
  · have hT : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun x hx => (he x hx).2.1 hp2
    have hkm : k * m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hk hm)
    change T.card ^ (k * m) ≤ _
    rw [hT, Finset.card_empty, zero_pow hkm]
    exact Nat.zero_le _
  have hb : ∀ x ∈ T, InBox X x := fun x hx => (he x hx).1
  have hd : ∀ x ∈ T, x.1 ^ 2 - 4 * x.2 < 0 :=
    fun x hx => sub_neg.mpr (hb x hx).2.2.2.1
  have hc : ∀ x ∈ T, IsCoprime x.1 x.2 := fun x hx => (hb x hx).2.2.2.2
  have hq : ∀ x ∈ T, 2 ≤ x.2 := by
    intro x hx
    have := (hb x hx).2.1
    omega
  have hqX : ∀ x ∈ T, x.2 ≤ (X : ℤ) := fun x hx => (hb x hx).2.2.1
  have hpQ : ∀ x ∈ T, ¬ (p : ℤ) ∣ x.2 := fun x hx => (he x hx).2.2.1
  have hpD : ∀ x ∈ T, ¬ (p : ℤ) ∣ x.1 ^ 2 - 4 * x.2 :=
    fun x hx => (he x hx).2.2.2.1
  have hr : ∀ x ∈ T, ∃ t, IsRank (x.1 : ZMod p) (x.2 : ZMod p) t ∧
      (p : ℤ) ^ (threshold k) ∣ U x.1 x.2 t := by
    intro x hx
    obtain ⟨t, ht, hv⟩ := (he x hx).2.2.2.2
    exact ⟨t, (first_iff p x.1 x.2 t).mp ht,
      (val_iff hp _ x.1 x.2 (hb x hx).2.1 (hc x hx) t ht.1).mp hv⟩
  have h := Atlas.Audit57.arithmeticBound T hp hp2 k hk X hX hXp m hm hd hc hq hqX hpQ hpD hr
  simpa only [coeff, T, mul_assoc] using h

-- Le choix de M est antérieur à ceux de X et p.
theorem uniform (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ X p : ℕ, 2 ≤ X → p.Prime → X < p ^ 4 →
      (paperSet X p (threshold k)).card ^ (k * s) ≤ M * X ^ k * p ^ s := by
  let m := (k + 1) * s
  have hm : 1 ≤ m := Nat.mul_pos (Nat.succ_pos k) hs
  let M := coeff k m * 2 ^ m + 1
  refine ⟨M, Nat.succ_pos _, ?_⟩
  intro X p hX hp hXp
  let N := (paperSet X p (threshold k)).card
  have h := paperBound k m X p hk hm hX hp hXp
  have hp1 : p + 1 ≤ 2 * p := by have := hp.two_le; omega
  have hM : coeff k m * 2 ^ m ≤ M ^ (k + 1) :=
    (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero k) M)
  have hpow : (N ^ (k * s)) ^ (k + 1) ≤ (M * X ^ k * p ^ s) ^ (k + 1) := by
    calc (N ^ (k * s)) ^ (k + 1)
        = N ^ (k * m) := by
          rw [← pow_mul, show k * s * (k + 1) = k * m by unfold m; ring]
      _ ≤ coeff k m * X ^ (k * (k + 1)) * (p + 1) ^ m := h
      _ ≤ coeff k m * X ^ (k * (k + 1)) * (2 * p) ^ m :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1 m)
      _ = coeff k m * 2 ^ m * X ^ (k * (k + 1)) * p ^ m := by rw [mul_pow]; ring
      _ ≤ M ^ (k + 1) * X ^ (k * (k + 1)) * p ^ m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM)
      _ = (M * X ^ k * p ^ s) ^ (k + 1) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        rw [show s * (k + 1) = m from Nat.mul_comm _ _]
  exact le_of_not_gt fun hgt => (not_lt_of_ge hpow)
    (Nat.pow_lt_pow_left hgt (Nat.succ_ne_zero k))

-- Les trois exemples testent le filtre, sans prétendre atteindre K(1) = 40.
theorem rankNine : First 3 9 22 2 := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn hlt
  have he : n = 1 := by omega
  subst n
  decide

theorem nineAtTwo : ((9, 22) : ℤ × ℤ) ∈ paperSet 22 3 2 := by
  have hc : IsCoprime (9 : ℤ) 22 := ⟨5, -2, by norm_num⟩
  rw [mem_paperSet]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, hc⟩,
    by norm_num, by norm_num, by norm_num, 2, rankNine, ?_⟩
  have hU : U (9 : ℤ) 22 2 = 9 := by norm_num [U_add_two]
  exact (val_iff Nat.prime_three 2 9 22 (by norm_num) hc 2 (by norm_num)).mpr
    (by rw [hU]; norm_num)

set_option maxRecDepth 8192 in
theorem nineNotAtThree : ((9, 22) : ℤ × ℤ) ∉ paperSet 22 3 3 := by
  intro he
  rw [mem_paperSet] at he
  obtain ⟨t, ht, hv⟩ := he.2.2.2.2
  obtain ⟨u, _, hu⟩ := first_unique Nat.prime_three 9 22 (by norm_num)
  have heq : t = 2 := (hu t ht).trans (hu 2 rankNine).symm
  subst t
  have hc : IsCoprime (9 : ℤ) 22 := he.1.2.2.2.2
  have hd := (val_iff Nat.prime_three 3 9 22 (by norm_num) hc 2 (by norm_num)).mp hv
  have hU : U (9 : ℤ) 22 2 = 9 := by norm_num [U_add_two]
  rw [hU] at hd
  exact (by decide : ¬ (3 : ℤ) ^ 3 ∣ 9) hd

theorem oneExcluded (X p K : ℕ) : ((1, 1) : ℤ × ℤ) ∉ paperSet X p K := by
  intro h
  have hQ : (1 : ℤ) < 1 := ((mem_paperSet _ _ _ _).mp h).1.2.1
  exact (lt_irrefl _ hQ)

end Atlas.Paper57
