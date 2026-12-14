/-
Atlas des no-go — papier « Lucas », lemme des produits (Lemma 5.7) : énoncé de bout en bout.

Ce fichier part des seules données entières des lignes, des couples (P, Q) avec P² − 4Q < 0,
pgcd(P, Q) = 1, 2 ≤ Q ≤ X, p ∤ Q et p^K | U_n(P, Q), et construit tout le reste :
* le corps L = corps de décomposition de ∏ (X² − P X + Q) sur ℚ (corps de nombres galoisien) ;
* une racine α de chaque X² − P X + Q dans 𝓞 L (entière : polynôme unitaire à coefficients
  entiers) et β = P − α ;
* α ∉ ℚ et ℚ(α) sans place réelle (une racine réelle donnerait (2r − P)² = P² − 4Q < 0) ;
* l'injectivité des racines (deux lignes de même racine sont égales, sinon la racine serait
  rationnelle) ;
* un idéal maximal 𝔓 au-dessus de p, avec n ∉ 𝔓 et β ∉ 𝔓 (Bézout) ;
* les tailles : pour tout plongement σ : L → ℂ, |σ α|² = Q ≤ X (car σ β = conj σ α).
Puis il applique `Atlas.ProductLemma.card_pow_le_of_lucas_lines`.

`lemma_5_7` : avec K = 5(k+1)·4^k, p⁴ > X ≥ 2, p ∤ n et p^K | U_n(P, Q) sur chaque ligne,
  |T|^(k m) ≤ C(k, m) · X^(k(k+1)) · n^m   pour tout m ≥ 1,
soit |T| ≪_{k,ε} n^(1/k) X^ε.
`lemma_5_7_rank` : la même borne sous l'hypothèse du papier, r_p = v_p(U_τ) ≥ K (τ rang
d'apparition, p impair, p ∤ Q D), avec n = p − ε dans chacune des classes ε = (D/p) = ±1
(passage par `LucasRank.lean`) : |T|^(k m) ≤ 2^(k m) C(k, m) X^(k(k+1)) (p+1)^m.
Aucun `sorry`, aucun axiome ajouté.
-/
import AtlasLean.ProductLemma
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Normal.Basic
import AtlasLean.LucasRank

open Polynomial NumberField ComplexConjugate

namespace Atlas.ProductLemmaFinal

theorem real_root_false (r : ℝ) (P Q : ℤ) (hD : P ^ 2 - 4 * Q < 0)
    (hr : r ^ 2 - P * r + Q = 0) : False := by
  have hD' : ((P : ℝ)) ^ 2 - 4 * Q < 0 := by exact_mod_cast hD
  nlinarith [sq_nonneg (2 * r - P)]

theorem conj_ne_of_root (z : ℂ) (P Q : ℤ) (hD : P ^ 2 - 4 * Q < 0)
    (hz : z ^ 2 - P * z + Q = 0) : conj z ≠ z := by
  intro h
  have him : z.im = 0 := by
    have := congrArg Complex.im h
    simp at this; linarith
  apply real_root_false z.re P Q hD
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp [pow_two, him] at h1
  nlinarith [h1]

theorem normSq_of_root (z : ℂ) (P Q : ℤ) (hD : P ^ 2 - 4 * Q < 0)
    (hz : z ^ 2 - P * z + Q = 0) : Complex.normSq z = Q := by
  have hc : (conj z) ^ 2 - P * conj z + Q = 0 := by
    have := congrArg conj hz
    simpa [map_sub, map_add, map_mul, map_pow, map_intCast] using this
  have hprod : (conj z - z) * (conj z - (P - z)) = 0 := by
    linear_combination hc - hz
  have h1 : conj z = P - z := by
    rcases mul_eq_zero.1 hprod with h | h
    · exact absurd (sub_eq_zero.1 h) (conj_ne_of_root z P Q hD hz)
    · exact sub_eq_zero.1 h
  have h2 : z * conj z = Q := by rw [h1]; linear_combination -hz
  rw [Complex.mul_conj] at h2
  exact_mod_cast h2

theorem norm_le_of_root (z : ℂ) (P Q : ℤ) (X : ℕ) (hD : P ^ 2 - 4 * Q < 0) (hQX : Q ≤ X)
    (hz : z ^ 2 - P * z + Q = 0) : ‖z‖ ≤ Real.sqrt X := by
  have h := normSq_of_root z P Q hD hz
  have h2 : ‖z‖ ^ 2 ≤ (X : ℝ) := by
    rw [Complex.sq_norm, h]; exact_mod_cast hQX
  simpa [abs_of_nonneg (norm_nonneg z)] using Real.abs_le_sqrt h2

variable {L : Type*} [Field L] [NumberField L]

theorem not_rat_of_root (a : L) (P Q : ℤ) (hD : P ^ 2 - 4 * Q < 0)
    (ha : a ^ 2 - P * a + Q = 0) : a ∉ (algebraMap ℚ L).range := by
  rintro ⟨q, rfl⟩
  have h : (q : ℚ) ^ 2 - P * q + Q = 0 := by
    apply (algebraMap ℚ L).injective
    simpa using ha
  have hD' : ((P : ℚ)) ^ 2 - 4 * Q < 0 := by exact_mod_cast hD
  nlinarith [sq_nonneg (2 * q - P)]

theorem nrRealPlaces_eq_zero_of_root (a : L) (P Q : ℤ) (hD : P ^ 2 - 4 * Q < 0)
    (ha : a ^ 2 - P * a + Q = 0) :
    InfinitePlace.nrRealPlaces (IntermediateField.adjoin ℚ {a}) = 0 := by
  classical
  set E := IntermediateField.adjoin ℚ {a}
  let g : E := ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
  have hg : g ^ 2 - P * g + Q = 0 := by
    apply Subtype.ext
    simpa [g] using ha
  rw [InfinitePlace.nrRealPlaces, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨w, hw⟩ => ?_⟩
  have hφ := InfinitePlace.isReal_iff.1 hw
  set φ := w.embedding
  have hz : (φ g) ^ 2 - P * φ g + Q = 0 := by
    have := congrArg φ hg
    simpa using this
  apply conj_ne_of_root (φ g) P Q hD hz
  have := congrArg (fun ψ : E →+* ℂ => ψ g) (ComplexEmbedding.isReal_iff.1 hφ)
  simpa [ComplexEmbedding.conjugate_coe_eq] using this


omit [NumberField L] in
theorem isIntegral_of_root (a : L) (P Q : ℤ) (ha : a ^ 2 - P * a + Q = 0) : IsIntegral ℤ a := by
  refine ⟨X ^ 2 + (C (-P) * X + C Q), monic_X_pow_add (degree_linear_lt.trans_le (by norm_num)), ?_⟩
  rw [eval₂_add, eval₂_X_pow, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
  simp only [map_neg, algebraMap_int_eq, eq_intCast]
  linear_combination ha

theorem not_mem_of_coprime {R : Type*} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {u v : ℤ}
    (huv : IsCoprime u v) (hv : (v : R) ∈ I) : (u : R) ∉ I := by
  intro hu
  obtain ⟨s, t, h⟩ := huv
  apply hI
  rw [Ideal.eq_top_iff_one]
  have : ((s * u + t * v : ℤ) : R) ∈ I := by
    push_cast; exact I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ hv)
  simpa [h] using this


open Classical in
/-- Le lemme des produits pour des lignes données par des couples d'entiers `(P, Q)`, dans un
corps galoisien `L` qui contient une racine de chaque `X² − P X + Q`. -/
theorem card_pow_le_of_roots [IsGalois ℚ L] (T : Finset (ℤ × ℤ))
    (hroot : ∀ x ∈ T, ∃ a : L, a ^ 2 - x.1 * a + x.2 = 0)
    {p : ℕ} (hp : p.Prime) {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn1 : 1 ≤ n) (hpn : ¬ p ∣ n)
    (k : ℕ) (hk : 1 ≤ k) (X : ℕ) (hX : 1 ≤ X) (m : ℕ) (hm : 1 ≤ m)
    (hD : ∀ x ∈ T, x.1 ^ 2 - 4 * x.2 < 0) (hPQ : ∀ x ∈ T, IsCoprime x.1 x.2)
    (hQ2 : ∀ x ∈ T, 2 ≤ x.2) (hQX : ∀ x ∈ T, x.2 ≤ X) (hpQ : ∀ x ∈ T, ¬ (p : ℤ) ∣ x.2)
    (hU : ∀ x ∈ T, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U x.1 x.2 n)
    (hlt : (2 * X ^ k) ^ 4 ^ k < p ^ K) :
    T.card ^ (k * m) ≤ (m ^ (m * 2 ^ m)) ^ (2 * k) * (2 ^ k * (k ^ k + k.factorial)) ^ m *
      (6 * 2 ^ (2 ^ k)) ^ (m * k) * X ^ (k * (k + 1)) * n ^ m := by
  -- racines
  have hroot2 : ∀ x : ℤ × ℤ, ∃ a : 𝓞 L, x ∈ T →
      ((a : 𝓞 L) : L) ^ 2 - x.1 * (a : L) + x.2 = 0 := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨a, ha⟩ := hroot x hx
      exact ⟨⟨a, isIntegral_of_root a x.1 x.2 ha⟩, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose α hα using hroot2
  let root : ℤ × ℤ → L := fun x => ((α x : 𝓞 L) : L)
  have hr : ∀ x ∈ T, root x ^ 2 - x.1 * root x + x.2 = 0 := fun x hx => hα x hx
  have hαL : ∀ x ∈ T, ((α x : 𝓞 L) : L) = root x := fun _ _ => rfl
  let β : ℤ × ℤ → 𝓞 L := fun x => (x.1 : 𝓞 L) - α x
  have hβL : ∀ x ∈ T, ((β x : 𝓞 L) : L) = x.1 - root x := fun x hx => by
    simp [β, hαL x hx]
  have hβr : ∀ x ∈ T, ((β x : 𝓞 L) : L) ^ 2 - x.1 * (β x : L) + x.2 = 0 := fun x hx => by
    rw [hβL x hx]; linear_combination hr x hx
  -- l'idéal au-dessus de p
  obtain ⟨𝔓, h𝔓, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 L)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact Atlas.ProductLemma.natCast_not_isUnit hp)
  have hp𝔓 : (p : 𝓞 L) ∈ 𝔓 := hle (Ideal.mem_span_singleton_self _)
  have hpZ : ((p : ℤ) : 𝓞 L) ∈ 𝔓 := by simpa using hp𝔓
  have hpirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.1 hp).irreducible
  have hn : (n : 𝓞 L) ∉ 𝔓 := by
    have hcop : IsCoprime (n : ℤ) (p : ℤ) :=
      ((hpirr.coprime_iff_not_dvd).2 (by exact_mod_cast hpn)).symm
    simpa using not_mem_of_coprime 𝔓 h𝔓.ne_top hcop hpZ
  have hr' : ∀ x ∈ T, α x ^ 2 - x.1 * α x + x.2 = (0 : 𝓞 L) := fun x hx => by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [map_sub, map_add, map_mul, map_pow, map_intCast, map_zero]
    exact hr x hx
  have hQ : ∀ x ∈ T, α x * β x = (x.2 : 𝓞 L) := fun x hx => by
    simp only [β]; linear_combination -(hr' x hx)
  have hβ : ∀ x ∈ T, β x ∉ 𝔓 := by
    intro x hx hmem
    have hcop : IsCoprime x.2 (p : ℤ) := ((hpirr.coprime_iff_not_dvd).2 (hpQ x hx)).symm
    apply not_mem_of_coprime 𝔓 h𝔓.ne_top hcop hpZ
    rw [← hQ x hx]; exact 𝔓.mul_mem_left _ hmem
  have hP : ∀ x ∈ T, α x + β x = (x.1 : 𝓞 L) := fun x _ => by simp [β]
  have hirr : ∀ x ∈ T, ((α x : 𝓞 L) : L) ∉ (algebraMap ℚ L).range := fun x hx => by
    rw [hαL x hx]; exact not_rat_of_root _ _ _ (hD x hx) (hr x hx)
  have himag : ∀ x ∈ T, InfinitePlace.nrRealPlaces
      (IntermediateField.adjoin ℚ {((α x : 𝓞 L) : L)}) = 0 := fun x hx => by
    rw [hαL x hx]; exact nrRealPlaces_eq_zero_of_root _ _ _ (hD x hx) (hr x hx)
  have hQ0 : ∀ x ∈ T, x.2 ≠ 0 := fun x hx => by have := hQ2 x hx; omega
  have hQ1 : ∀ x ∈ T, x.2.natAbs ≠ 1 := fun x hx => by have := hQ2 x hx; omega
  have hinj : Set.InjOn α T := by
    intro x hx y hy hxy
    have hxy' : root x = root y := by rw [← hαL x hx, ← hαL y hy, hxy]
    have h1 := hr x hx
    have h2 := hr y hy
    rw [hxy'] at h1
    by_cases hP : x.1 = y.1
    · have hQ : x.2 = y.2 := by
        have : ((x.2 : ℤ) : L) = (y.2 : L) := by
          rw [hP] at h1; linear_combination h1 - h2
        exact_mod_cast this
      exact Prod.ext hP hQ
    · exfalso
      apply not_rat_of_root (root y) y.1 y.2 (hD y hy) h2
      refine ⟨((x.2 - y.2 : ℤ) : ℚ) / ((x.1 - y.1 : ℤ) : ℚ), ?_⟩
      have hne : ((x.1 : L) - y.1) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hP
      rw [map_div₀, map_intCast, map_intCast, div_eq_iff (by push_cast; exact hne)]
      push_cast
      linear_combination h1 - h2
  have hQX' : ∀ x ∈ T, x.2.natAbs ≤ X := fun x hx => by
    have := hQ2 x hx; have := hQX x hx; omega
  -- tailles
  have hc : (1 : ℝ) ≤ Real.sqrt X := by
    rw [Real.one_le_sqrt]; exact_mod_cast hX
  have hα' : ∀ x ∈ T, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ ((α x : 𝓞 L) : L)‖ ≤ Real.sqrt X := by
    intro x hx σ
    apply norm_le_of_root _ x.1 x.2 X (hD x hx) (hQX x hx)
    have := congrArg σ (hr x hx)
    rw [hαL x hx]; simpa using this
  have hβ' : ∀ x ∈ T, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ ((β x : 𝓞 L) : L)‖ ≤ Real.sqrt X := by
    intro x hx σ
    apply norm_le_of_root _ x.1 x.2 X (hD x hx) (hQX x hx)
    have := congrArg σ (hβr x hx)
    simpa using this
  have hlt' : (2 * Real.sqrt X ^ (2 * k)) ^ 4 ^ k < ((p ^ K : ℕ) : ℝ) := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
    exact_mod_cast hlt
  exact Atlas.ProductLemma.card_pow_le_of_lucas_lines 𝔓 hp hp𝔓 hK hn T k (fun x => x.1)
    (fun x => x.2) α β hP hQ hPQ hirr himag hQ0 hQ1 hinj hU hβ (Real.sqrt X) hc hα' hβ' hlt'
    hk hn1 X hX hQX' m hm


/-- Le polynôme dont le corps de décomposition porte toutes les lignes. -/
noncomputable def linesPoly (T : Finset (ℤ × ℤ)) : ℚ[X] :=
  ∏ x ∈ T, (C (1 : ℚ) * X ^ 2 + C (-(x.1 : ℚ)) * X + C (x.2 : ℚ))

theorem exists_root_in_splittingField (T : Finset (ℤ × ℤ)) :
    ∀ x ∈ T, ∃ a : (linesPoly T).SplittingField, a ^ 2 - x.1 * a + x.2 = 0 := by
  intro x hx
  set g : ℚ[X] := C (1 : ℚ) * X ^ 2 + C (-(x.1 : ℚ)) * X + C (x.2 : ℚ)
  have hg2 : g.degree = 2 := degree_quadratic one_ne_zero
  have hmon : ∀ y ∈ T, (C (1 : ℚ) * X ^ 2 + C (-(y.1 : ℚ)) * X + C (y.2 : ℚ)).Monic := by
    intro y _
    rw [C_1, one_mul, add_assoc]
    exact monic_X_pow_add (degree_linear_lt.trans_le (by norm_num))
  have hf0 : (linesPoly T).map (algebraMap ℚ (linesPoly T).SplittingField) ≠ 0 :=
    ((monic_prod_of_monic _ _ hmon).map _).ne_zero
  have hdvd : g.map (algebraMap ℚ (linesPoly T).SplittingField) ∣
      (linesPoly T).map (algebraMap ℚ (linesPoly T).SplittingField) :=
    Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ hx)
  have hs := (SplittingField.splits (linesPoly T)).of_dvd hf0 hdvd
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by rw [degree_map, hg2]; norm_num)
  refine ⟨a, ?_⟩
  simp [g] at ha
  linear_combination ha

instance (T : Finset (ℤ × ℤ)) : NumberField (linesPoly T).SplittingField where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ _).injective

instance (T : Finset (ℤ × ℤ)) : IsGalois ℚ (linesPoly T).SplittingField :=
  isGalois_iff.2 ⟨inferInstance, inferInstance⟩


/-- **Lemme des produits, de bout en bout.** Pour des couples d'entiers `(P, Q)` à discriminant
`P² − 4Q < 0`, premiers entre eux, `2 ≤ Q ≤ X`, `p ∤ Q` et `p^K ∣ U_n(P, Q)`, avec `p ∤ n` et
`(2 X^k)^(4^k) < p^K`, le nombre de couples vérifie `|T|^(k m) ≤ C(k, m) · X^(k(k+1)) · n^m`.
Aucun corps n'est donné : il est construit (corps de décomposition des `X² − P X + Q`). -/
theorem card_pow_le_of_integer_lines (T : Finset (ℤ × ℤ))
    {p : ℕ} (hp : p.Prime) {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn1 : 1 ≤ n) (hpn : ¬ p ∣ n)
    (k : ℕ) (hk : 1 ≤ k) (X : ℕ) (hX : 1 ≤ X) (m : ℕ) (hm : 1 ≤ m)
    (hD : ∀ x ∈ T, x.1 ^ 2 - 4 * x.2 < 0) (hPQ : ∀ x ∈ T, IsCoprime x.1 x.2)
    (hQ2 : ∀ x ∈ T, 2 ≤ x.2) (hQX : ∀ x ∈ T, x.2 ≤ X) (hpQ : ∀ x ∈ T, ¬ (p : ℤ) ∣ x.2)
    (hU : ∀ x ∈ T, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U x.1 x.2 n)
    (hlt : (2 * X ^ k) ^ 4 ^ k < p ^ K) :
    T.card ^ (k * m) ≤ (m ^ (m * 2 ^ m)) ^ (2 * k) * (2 ^ k * (k ^ k + k.factorial)) ^ m *
      (6 * 2 ^ (2 ^ k)) ^ (m * k) * X ^ (k * (k + 1)) * n ^ m :=
  card_pow_le_of_roots (L := (linesPoly T).SplittingField) T (exists_root_in_splittingField T)
    hp hK hn1 hpn k hk X hX m hm hD hPQ hQ2 hQX hpQ hU hlt

/-- Forme du lemme 5.7 du papier : `K = 5(k+1)4^k` et `p > X^(1/4)` (soit `X < p⁴`). -/
theorem lemma_5_7 (T : Finset (ℤ × ℤ))
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn1 : 1 ≤ n) (hpn : ¬ p ∣ n)
    (k : ℕ) (hk : 1 ≤ k) (X : ℕ) (hX : 2 ≤ X) (hXp : X < p ^ 4) (m : ℕ) (hm : 1 ≤ m)
    (hD : ∀ x ∈ T, x.1 ^ 2 - 4 * x.2 < 0) (hPQ : ∀ x ∈ T, IsCoprime x.1 x.2)
    (hQ2 : ∀ x ∈ T, 2 ≤ x.2) (hQX : ∀ x ∈ T, x.2 ≤ X) (hpQ : ∀ x ∈ T, ¬ (p : ℤ) ∣ x.2)
    (hU : ∀ x ∈ T, (p : ℤ) ^ (5 * (k + 1) * 4 ^ k) ∣ Atlas.LucasWieferich.U x.1 x.2 n) :
    T.card ^ (k * m) ≤ (m ^ (m * 2 ^ m)) ^ (2 * k) * (2 ^ k * (k ^ k + k.factorial)) ^ m *
      (6 * 2 ^ (2 ^ k)) ^ (m * k) * X ^ (k * (k + 1)) * n ^ m := by
  have hlt : (2 * X ^ k) ^ 4 ^ k < p ^ (5 * (k + 1) * 4 ^ k) :=
    calc (2 * X ^ k) ^ 4 ^ k ≤ (X ^ (k + 1)) ^ 4 ^ k := by
          apply Nat.pow_le_pow_left
          rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hX
      _ = X ^ ((k + 1) * 4 ^ k) := (pow_mul _ _ _).symm
      _ < (p ^ 4) ^ ((k + 1) * 4 ^ k) := Nat.pow_lt_pow_left hXp (by positivity)
      _ = p ^ (4 * ((k + 1) * 4 ^ k)) := (pow_mul _ _ _).symm
      _ ≤ p ^ (5 * (k + 1) * 4 ^ k) := by
          apply Nat.pow_le_pow_right hp.pos
          rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
  exact card_pow_le_of_integer_lines T hp (by positivity) hn1 hpn k hk X (by omega) m hm hD hPQ
    hQ2 hQX hpQ hU hlt

/-- **Lemme 5.7 du papier, à partir de r_p.** Pour p premier impair avec p⁴ > X ≥ 2, k, m ≥ 1,
et des lignes (P, Q) imaginaires, primitives, 2 ≤ Q ≤ X, p ∤ Q D, dont le rang d'apparition τ
vérifie r_p = v_p(U_τ) ≥ K = 5(k+1)4^k :
  |T|^(k m) ≤ 2^(k m) · C(k, m) · X^(k(k+1)) · (p+1)^m,
soit |T| ≪_{k,ε} p^(1/k) X^ε. Les deux classes ε = (D/p) = ±1 sont traitées séparément, avec
n = p − ε, comme dans le papier. -/
theorem lemma_5_7_rank (T : Finset (ℤ × ℤ)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) (hk : 1 ≤ k) (X : ℕ) (hX : 2 ≤ X) (hXp : X < p ^ 4) (m : ℕ) (hm : 1 ≤ m)
    (hD : ∀ x ∈ T, x.1 ^ 2 - 4 * x.2 < 0) (hPQ : ∀ x ∈ T, IsCoprime x.1 x.2)
    (hQ2 : ∀ x ∈ T, 2 ≤ x.2) (hQX : ∀ x ∈ T, x.2 ≤ X) (hpQ : ∀ x ∈ T, ¬ (p : ℤ) ∣ x.2)
    (hpD : ∀ x ∈ T, ¬ (p : ℤ) ∣ x.1 ^ 2 - 4 * x.2)
    (hr : ∀ x ∈ T, ∃ τ, Atlas.LucasWieferich.IsRank (x.1 : ZMod p) (x.2 : ZMod p) τ ∧
      (p : ℤ) ^ (5 * (k + 1) * 4 ^ k) ∣ Atlas.LucasWieferich.U x.1 x.2 τ) :
    T.card ^ (k * m) ≤ 2 ^ (k * m) * ((m ^ (m * 2 ^ m)) ^ (2 * k) *
      (2 ^ k * (k ^ k + k.factorial)) ^ m * (6 * 2 ^ (2 ^ k)) ^ (m * k) * X ^ (k * (k + 1)) *
      (p + 1) ^ m) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set Kk := 5 * (k + 1) * 4 ^ k
  set Cst := (m ^ (m * 2 ^ m)) ^ (2 * k) * (2 ^ k * (k ^ k + k.factorial)) ^ m *
    (6 * 2 ^ (2 ^ k)) ^ (m * k) * X ^ (k * (k + 1))
  let e : ℤ × ℤ → ZMod p := fun x => (((x.1 ^ 2 - 4 * x.2 : ℤ)) : ZMod p) ^ (p / 2)
  let T₁ := T.filter (fun x => e x = 1)
  let T₂ := T.filter (fun x => ¬ e x = 1)
  have hp2le := hp.two_le
  have hdiv1 : ¬ p ∣ p - 1 := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have hdiv2 : ¬ p ∣ p + 1 := fun h => by
    have := (Nat.dvd_add_right (dvd_refl p)).1 h
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hb1 : T₁.card ^ (k * m) ≤ Cst * (p + 1) ^ m := by
    have h := lemma_5_7 T₁ hp (n := p - 1) (by omega) hdiv1 k hk X hX hXp m hm
      (fun x hx => hD x (Finset.mem_filter.1 hx).1) (fun x hx => hPQ x (Finset.mem_filter.1 hx).1)
      (fun x hx => hQ2 x (Finset.mem_filter.1 hx).1) (fun x hx => hQX x (Finset.mem_filter.1 hx).1)
      (fun x hx => hpQ x (Finset.mem_filter.1 hx).1) (fun x hx => by
        obtain ⟨hxT, hex⟩ := Finset.mem_filter.1 hx
        obtain ⟨τ, hτ, hK⟩ := hr x hxT
        exact (Atlas.LucasRank.pow_dvd_U_p_sub_eps p hp2 x.1 x.2 (hpQ x hxT) (hpD x hxT)
          hτ hK).1 hex)
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m))
  have hb2 : T₂.card ^ (k * m) ≤ Cst * (p + 1) ^ m := by
    exact lemma_5_7 T₂ hp (n := p + 1) (by omega) hdiv2 k hk X hX hXp m hm
      (fun x hx => hD x (Finset.mem_filter.1 hx).1) (fun x hx => hPQ x (Finset.mem_filter.1 hx).1)
      (fun x hx => hQ2 x (Finset.mem_filter.1 hx).1) (fun x hx => hQX x (Finset.mem_filter.1 hx).1)
      (fun x hx => hpQ x (Finset.mem_filter.1 hx).1) (fun x hx => by
        obtain ⟨hxT, hex⟩ := Finset.mem_filter.1 hx
        obtain ⟨τ, hτ, hK⟩ := hr x hxT
        have hD0 : (((x.1 ^ 2 - 4 * x.2 : ℤ)) : ZMod p) ≠ 0 := fun h =>
          hpD x hxT ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h)
        have hneg : e x = -1 := (ZMod.pow_div_two_eq_neg_one_or_one p hD0).resolve_left hex
        exact (Atlas.LucasRank.pow_dvd_U_p_sub_eps p hp2 x.1 x.2 (hpQ x hxT) (hpD x hxT)
          hτ hK).2 hneg)
  have hsplit : T.card = T₁.card + T₂.card := (Finset.card_filter_add_card_filter_not _).symm
  have hmax : T.card ≤ 2 * max T₁.card T₂.card := by
    rw [hsplit]; omega
  calc T.card ^ (k * m) ≤ (2 * max T₁.card T₂.card) ^ (k * m) := Nat.pow_le_pow_left hmax _
    _ = 2 ^ (k * m) * (max T₁.card T₂.card) ^ (k * m) := mul_pow _ _ _
    _ ≤ 2 ^ (k * m) * (Cst * (p + 1) ^ m) := by
        apply Nat.mul_le_mul_left
        rcases le_total T₁.card T₂.card with h | h
        · rw [max_eq_right h]; exact hb2
        · rw [max_eq_left h]; exact hb1

end Atlas.ProductLemmaFinal
