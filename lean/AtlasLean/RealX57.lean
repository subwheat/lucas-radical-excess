import AtlasLean.Paper57
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemme 5.7 pour X réel, sous la forme du papier

`Atlas.Paper57.uniform` traite un entier X. Ce fichier ajoute les deux pas qui restaient
hors Lean :

* `InBoxR`, `EligibleR`, `paperSetR` : l'ensemble B_X du papier pour X réel
  (1 < Q ≤ X avec Q entier), et `mem_paperSetR` qui prouve que `paperSetR X p K`
  contient exactement les lignes éligibles ;
* `lemma_5_7` : pour tout k ≥ 1 et tout ε > 0, il existe C > 0 tel que, pour tout réel
  X ≥ 2 et tout premier p avec X < p⁴,
  #{lignes de B_X avec p ∤ 2QD et r_p ≥ 5(k+1)4^k} ≤ C · p^(1/k) · X^ε.
  C'est la lecture « ≪_k p^(1/k) X^(o(1)) » du lemme 5.7, avec C qui dépend de k et ε
  seulement.
-/

namespace Atlas.RealX57

open Atlas.LucasWieferich Atlas.Paper57

/-- B_X pour X réel : 0 < P, 1 < Q ≤ X, P² < 4Q, P et Q premiers entre eux. -/
def InBoxR (X : ℝ) (x : ℤ × ℤ) : Prop :=
  0 < x.1 ∧ 1 < x.2 ∧ (x.2 : ℝ) ≤ X ∧ x.1 ^ 2 < 4 * x.2 ∧ IsCoprime x.1 x.2

/-- Les lignes comptées par le lemme 5.7, pour X réel (mêmes conditions que `Eligible`). -/
def EligibleR (X : ℝ) (p K : ℕ) (x : ℤ × ℤ) : Prop :=
  InBoxR X x ∧ p ≠ 2 ∧ (¬ (p : ℤ) ∣ x.2) ∧ (¬ (p : ℤ) ∣ x.1 ^ 2 - 4 * x.2) ∧
  ∃ t, First p x.1 x.2 t ∧ K ≤ padicValInt p (U x.1 x.2 t)

/-- L'ensemble fini des lignes comptées, pour X réel. -/
noncomputable def paperSetR (X : ℝ) (p K : ℕ) : Finset (ℤ × ℤ) :=
  paperSet ⌊X⌋₊ p K

theorem inBoxR_iff {X : ℝ} (hX : 0 ≤ X) (x : ℤ × ℤ) :
    InBoxR X x ↔ InBox ⌊X⌋₊ x := by
  unfold InBoxR InBox
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, ?_, h4, h5⟩
    have hq : (x.2.toNat : ℝ) ≤ X := by
      have : ((x.2.toNat : ℤ) : ℝ) = (x.2 : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      rw [← this] at h3
      exact_mod_cast h3
    have := Nat.le_floor hq
    have h' : ((x.2.toNat : ℕ) : ℤ) ≤ ((⌊X⌋₊ : ℕ) : ℤ) := by exact_mod_cast this
    rwa [Int.toNat_of_nonneg (by omega)] at h'
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, ?_, h4, h5⟩
    have h3' : (x.2 : ℝ) ≤ ((⌊X⌋₊ : ℕ) : ℝ) := by exact_mod_cast h3
    exact h3'.trans (Nat.floor_le hX)

theorem eligibleR_iff {X : ℝ} (hX : 0 ≤ X) (p K : ℕ) (x : ℤ × ℤ) :
    EligibleR X p K x ↔ Eligible ⌊X⌋₊ p K x := by
  unfold EligibleR Eligible
  rw [inBoxR_iff hX]

/-- `paperSetR X p K` contient exactement les lignes de B_X qui satisfont les conditions
du lemme 5.7 : aucune ligne n'est omise. -/
theorem mem_paperSetR {X : ℝ} (hX : 0 ≤ X) (p K : ℕ) (x : ℤ × ℤ) :
    x ∈ paperSetR X p K ↔ EligibleR X p K x := by
  unfold paperSetR
  rw [mem_paperSet, eligibleR_iff hX]

/-- Lemme 5.7, X réel : pour tout k ≥ 1 et tout ε > 0, il existe C > 0 (dépendant de k et ε
seulement) tel que, pour tout réel X ≥ 2 et tout premier p avec X < p⁴, le nombre de lignes
de B_X avec p ∤ 2QD et r_p ≥ 5(k+1)4^k est au plus C · p^(1/k) · X^ε. -/
theorem lemma_5_7 (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (p : ℕ), 2 ≤ X → p.Prime → X < (p : ℝ) ^ 4 →
      ((paperSetR X p (threshold k)).card : ℝ) ≤
        C * (p : ℝ) ^ ((1 : ℝ) / k) * X ^ ε := by
  -- s ≥ 1 avec 1/s ≤ ε
  obtain ⟨s, hs⟩ := exists_nat_gt (1 / ε)
  have hs1 : 1 ≤ s := by
    have : (0 : ℝ) < s := lt_trans (by positivity) hs
    exact_mod_cast this
  have hsε : (1 : ℝ) / s ≤ ε := by
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    rw [div_le_iff₀ hs0]
    rw [div_lt_iff₀ hε] at hs
    linarith
  obtain ⟨M, hM1, hM⟩ := uniform k s hk hs1
  have hks : k * s ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hksR : (0 : ℝ) < ((k * s : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hks
  refine ⟨(M : ℝ) ^ ((1 : ℝ) / ((k * s : ℕ) : ℝ)), by positivity, ?_⟩
  intro X p hX hp hXp
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set n := ⌊X⌋₊ with hn
  have hn2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast hX)
  have hnX : (n : ℝ) ≤ X := Nat.floor_le hX0
  have hnp : n < p ^ 4 := by
    have : (n : ℝ) < ((p ^ 4 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set N := (paperSetR X p (threshold k)).card with hN
  have hbound : N ^ (k * s) ≤ M * n ^ k * p ^ s := hM n p hn2 hp hnp
  -- passage aux réels
  have hboundR : (N : ℝ) ^ (k * s) ≤ (M : ℝ) * X ^ k * (p : ℝ) ^ s := by
    have h1 : ((N ^ (k * s) : ℕ) : ℝ) ≤ ((M * n ^ k * p ^ s : ℕ) : ℝ) := by
      exact_mod_cast hbound
    push_cast at h1
    refine h1.trans ?_
    have hpk : (0 : ℝ) ≤ (p : ℝ) ^ s := by positivity
    have hMn : (0 : ℝ) ≤ (M : ℝ) := by positivity
    gcongr
  -- racine (k s)-ième
  set e : ℝ := 1 / ((k * s : ℕ) : ℝ) with he
  have he0 : 0 ≤ e := by positivity
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hroot : ((N : ℝ) ^ (k * s)) ^ e = N := by
    rw [he, one_div]
    exact Real.pow_rpow_inv_natCast hN0 hks
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hstep : (N : ℝ) ≤ ((M : ℝ) * X ^ k * (p : ℝ) ^ s) ^ e := by
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) hboundR he0
  have hsplit : ((M : ℝ) * X ^ k * (p : ℝ) ^ s) ^ e =
      (M : ℝ) ^ e * (X ^ k) ^ e * ((p : ℝ) ^ s) ^ e := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have hXe : (X ^ k) ^ e = X ^ ((1 : ℝ) / s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0, he]
    congr 1
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
    push_cast
    field_simp
  have hpe : ((p : ℝ) ^ s) ^ e = (p : ℝ) ^ ((1 : ℝ) / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, he]
    congr 1
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
    push_cast
    field_simp
  have hXε : X ^ ((1 : ℝ) / s) ≤ X ^ ε := Real.rpow_le_rpow_of_exponent_le hX1 hsε
  calc (N : ℝ) ≤ ((M : ℝ) * X ^ k * (p : ℝ) ^ s) ^ e := hstep
    _ = (M : ℝ) ^ e * X ^ ((1 : ℝ) / s) * (p : ℝ) ^ ((1 : ℝ) / k) := by
        rw [hsplit, hXe, hpe]
    _ ≤ (M : ℝ) ^ e * X ^ ε * (p : ℝ) ^ ((1 : ℝ) / k) := by
        gcongr
    _ = (M : ℝ) ^ e * (p : ℝ) ^ ((1 : ℝ) / k) * X ^ ε := by ring

end Atlas.RealX57
