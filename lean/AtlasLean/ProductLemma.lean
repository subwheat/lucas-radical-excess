/-
Atlas des no-go — papier « Lucas », lemme des produits (Lemma 5.7) : l'argument.

Le lemme 5.7 borne le nombre de lignes (P,Q) de hauteur ≤ X sur lesquelles p^K divise U_τ.
Sa preuve a cinq étapes : résidus, séparation, choix des places, comptage des représentations,
conclusion. Ce fichier vérifie :
* les étapes « résidus » et « séparation » (deux versions, dont une qui ne dépend que du degré
  de l'élément et pas du corps ambiant), l'inégalité de tailles, le comptage final ;
* leur assemblage en un « squelette » du lemme (`choose_le_of_lines`) : C(M, k) ≤ r·n, sous
  des hypothèses explicites ;
* un lemme de moyenne (`exists_choice_card_ge`) pour le choix des places et un lemme des signes
  (`inverted_set_empty`) pour le comptage des représentations.
* le branchement sur des lignes de Lucas (`choose_le_of_lucas_lines`) : le degré ≤ 4^k des
  différences croisées et le lien entre p^K | U_n et la congruence des racines sont démontrés.
* la non-ramification (`pow_dvd_of_mem_pow`, `notMem_sq_of_not_dvd_discr`) : si p ∤ disc F,
  alors p ∉ 𝔓², et alors les entiers rationnels de 𝔓^K sont multiples de p^K ;
  d'où `choose_le_of_lucas_lines_disc`.
* le passage final (`exists_choice_card_mul_ge`, `pow_le_of_choose_le`,
  `card_bound_of_choices`) : si chaque ligne est gardée par une fraction ≥ 2^(-w) des choix et
  si les lignes gardées vérifient C(M', k) ≤ R, alors M ≤ 2^w M' et (M' + 1 - k)^k ≤ k! R.
Il reste UNE hypothèse arithmétique non démontrée pour les données de Lucas : la borne r sur le
nombre de représentations (places au-dessus des premiers de Q, théorie de Galois du compositum,
unités, d_k(N)). La ramification de p n'est plus une hypothèse :
`choose_le_of_lucas_lines_any` travaille modulo 𝔓^(eK), e = indice de ramification.
Pour la borne r : `prod_Q_eq_of_prod_eq`, `card_same_prod_le` (un produit détermine
N = ∏ Q_i, sous l'hypothèse de valuation aux places choisies).
`card_units_le_six`, `ncard_generators_le_six` : dans un corps quadratique imaginaire, au plus
6 unités, donc un idéal principal a au plus 6 générateurs.
Places : `not_both_mem`, `intValuation_eq_of_notMem`, `card_le_two_mul_card_not`,
`card_piFinset_le_two_pow_mul` (copremiers, valuation en une place qui évite β, moitié des
places sous un automorphisme échangeant α et β, fraction 2^(-ω) des choix).
Branchement Galois : `exists_algEquiv_swap` (σ(α) = β dans F galoisien),
`card_primes_le_two_mul_avoid`, `card_primes_le_two_mul_avoid_of_lucas`.
Assemblage des places : `intValuation_natCast_eq_pow`, `factorization_eq_of_intValuation_eq`,
`prod_Q_eq_of_cross_eq` (aux places choisies, deux produits croisés égaux de lignes gardées
ont même N = ∏ |Q_i|), `exists_mem_choice_card_mul_ge`, `natCast_not_isUnit`,
`exists_places_same_N` (il existe un choix d'une place au-dessus de chaque ℓ ∈ Λ qui garde
au moins |T| / 2^w lignes, w = nombre maximal de facteurs premiers d'un Q, sur lesquelles
l'égalité croisée force le même N).
Comptage : `card_same_N_le`, `card_cross_le` (si au plus m lignes gardées partagent un même |Q|
et d(N) ≤ δ, l'hypothèse `hr` du squelette vaut avec r = (m δ)^k).
Même idéal : `le_absNorm_of_mem`, `span_eq_prod_places` (ligne gardée, |N(α)| = Q ⇒
(α) = ∏ (ω ℓ)^(v_ℓ(Q)), par divisibilité et égalité des normes), `ncard_kept_alpha_le_six`
(corps quadratique imaginaire : au plus 6 valeurs de α gardées pour un même Q).
Corps fixé : `norm_eq_of_quadratic` (N(α) = Q), `finite_generators`,
`choose_le_of_lucas_lines_field`, `card_le_of_lucas_lines_field` : POUR DES LIGNES D'UN MÊME
CORPS QUADRATIQUE IMAGINAIRE, le lemme est démontré de bout en bout sous forme explicite :
|T| ≤ 2^w M' avec (M' + 1 − k)^k ≤ k! (6δ)^k n, δ ≥ d(N).
Corps différents : `card_same_N_le_labels`, `card_cross_le_labels` (comptage par (corps, Q)),
`card_kept_same_field_le_six` (restriction des places de L à un sous-corps quadratique),
`fix_alpha_of_fix_prod` (un automorphisme qui fixe w = ∏ α/β fixe chaque α),
`adjoin_le_of_cross` (les corps des lignes sont dans ℚ(w)), `finrank_adjoin_eq_two`,
`choose_le_of_lucas_lines_general` : LE LEMME EST DÉMONTRÉ POUR DES LIGNES DE CORPS
QUADRATIQUES IMAGINAIRES DIFFÉRENTS, sous forme explicite C(|T'|, k) ≤ (6 ρ δ)^k n avec
|T| ≤ 2^t |T'|, où ρ majore le nombre de sous-corps quadratiques de ℚ(w).
Borne ρ : `ncard_subfields_le`, `finrank_adjoin_prod_le`, `choose_le_of_lucas_lines_closed`
(ρ = 2^(2^k), plus d'hypothèse sur les sous-corps).
Partie analytique : `succ_pow_le`, `card_divisors_pow_le` (d(n)^m ≤ m^(m 2^m) n),
`two_pow_card_primeFactors_le`, `card_pow_le_of_lucas_lines` :
|T|^(k m) ≤ C(k, m) X^(k(k+1)) n^m, soit |T| ≪ n^(1/k) X^ε.
Le branchement sur les couples d'entiers (P, Q) est dans `ProductLemmaFinal.lean` (`lemma_5_7`).
Aucun `sorry`, aucun axiome ajouté.
-/
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import AtlasLean.LucasWieferich

namespace Atlas.ProductLemma

open scoped NumberField
open Finset

/-! ## Étape « résidus » : une racine n-ième de l'unité est déterminée par sa réduction -/

section Residus

variable {R k : Type*} [CommRing R] [Field k] (π : R →+* k)

/-- Si tout élément de réduction non nulle est inversible (anneau local), si `n ≠ 0` dans le
corps résiduel, alors deux racines `n`-ièmes de l'unité de même réduction sont égales. -/
theorem root_unique (hunit : ∀ x : R, π x ≠ 0 → IsUnit x) {n : ℕ} (hn : (n : k) ≠ 0)
    {x y : R} (hx : x ^ n = 1) (hy : y ^ n = 1) (h : π x = π y) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hπx : π x ≠ 0 := by
    intro h0
    have := congrArg π hx
    rw [map_pow, h0, zero_pow hn0, map_one] at this
    exact zero_ne_one this
  have hS : IsUnit (∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)) := by
    apply hunit
    rw [map_sum]
    have : ∀ i ∈ range n, π (x ^ i * y ^ (n - 1 - i)) = π x ^ (n - 1) := by
      intro i hi
      rw [map_mul, map_pow, map_pow, ← h, ← pow_add]
      congr 1
      have := mem_range.1 hi
      omega
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
    exact mul_ne_zero hn (pow_ne_zero _ hπx)
  have hmul : (∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)) * (x - y) = 0 := by
    rw [(Commute.all x y).geom_sum₂_mul, hx, hy, sub_self]
  have := hS.mul_right_eq_zero.1 hmul
  exact sub_eq_zero.1 this

/-- Donc il y a au plus `n` racines `n`-ièmes de l'unité dans `R`. -/
theorem ncard_roots_le (hunit : ∀ x : R, π x ≠ 0 → IsUnit x) {n : ℕ} (hn : (n : k) ≠ 0) :
    {x : R | x ^ n = 1}.ncard ≤ n := by
  classical
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hinj : Set.InjOn π {x : R | x ^ n = 1} := fun x hx y hy h =>
    root_unique π hunit hn hx hy h
  have hsub : π '' {x : R | x ^ n = 1} ⊆ ((Polynomial.nthRoots n (1 : k)).toFinset : Set k) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn0]
    rw [← map_pow, show x ^ n = 1 from hx, map_one]
  calc {x : R | x ^ n = 1}.ncard = (π '' {x : R | x ^ n = 1}).ncard :=
        by
        simp only [Set.ncard, hinj.encard_image]
    _ ≤ ((Polynomial.nthRoots n (1 : k)).toFinset : Set k).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Polynomial.nthRoots n (1 : k)).toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (Polynomial.nthRoots n (1 : k)) := Multiset.toFinset_card_le _
    _ ≤ n := Polynomial.card_nthRoots n 1

end Residus

/-! ## Étape « séparation » : un entier algébrique petit dans une grande puissance de 𝔓 est nul -/

section Separation

variable {F : Type*} [Field F] [NumberField F]

/-- Si `p ∈ 𝔓 ≠ ⊤`, alors `p` divise la norme absolue de `𝔓`. -/
theorem prime_dvd_absNorm (𝔓 : Ideal (𝓞 F)) (h𝔓 : 𝔓 ≠ ⊤) {p : ℕ} (hp : p.Prime)
    (hp𝔓 : (p : 𝓞 F) ∈ 𝔓) : p ∣ Ideal.absNorm 𝔓 := by
  have hle : Ideal.span {(p : 𝓞 F)} ≤ 𝔓 := (Ideal.span_singleton_le_iff_mem _).2 hp𝔓
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_singleton] at hdvd
  have hnorm : Algebra.norm ℤ (p : 𝓞 F) = (p : ℤ) ^ Module.finrank ℤ (𝓞 F) := by
    have := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (p : ℤ)
    simpa using this
  rw [hnorm, Int.natAbs_pow, Int.natAbs_natCast] at hdvd
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [pow_zero] at hi
    exact absurd (Ideal.absNorm_eq_one_iff.1 hi) h𝔓
  · rw [hi]; exact dvd_pow_self p hipos.ne'

/-- **Séparation.** Soit `A` un entier de `F` dont tous les conjugués complexes sont de module
`≤ B`. Si `A ∈ 𝔓^K` pour un idéal propre `𝔓` contenant `p`, et si `B^[F:ℚ] < p^K`, alors `A = 0`. -/
theorem eq_zero_of_mem_pow_of_conj_le (A : 𝓞 F) (𝔓 : Ideal (𝓞 F)) (h𝔓 : 𝔓 ≠ ⊤) {p : ℕ}
    (hp : p.Prime) (hp𝔓 : (p : 𝓞 F) ∈ 𝔓) (K : ℕ) (hA : A ∈ 𝔓 ^ K) (B : ℝ)
    (hB : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (A : F)‖ ≤ B)
    (hlt : B ^ Module.finrank ℚ F < (p : ℝ) ^ K) : A = 0 := by
  by_contra hA0
  have h1 : p ^ K ∣ Ideal.absNorm (𝔓 ^ K) := by
    rw [map_pow]; exact pow_dvd_pow_of_dvd (prime_dvd_absNorm 𝔓 h𝔓 hp hp𝔓) K
  have h2 : Ideal.absNorm (𝔓 ^ K) ∣ (Algebra.norm ℤ A).natAbs := by
    rw [← Ideal.absNorm_span_singleton]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hA)
  have hN0 : Algebra.norm ℤ A ≠ 0 := Algebra.norm_ne_zero_iff.2 hA0
  have h3 : p ^ K ≤ (Algebra.norm ℤ A).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hN0) (h1.trans h2)
  have h4 : ((Algebra.norm ℤ A).natAbs : ℝ) = ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ (A : F))‖ := by
    rw [← Algebra.coe_norm_int]
    simp [Nat.cast_natAbs]
  have h5 : ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ (A : F))‖ ≤ B ^ Module.finrank ℚ F := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod]
    calc ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (A : F)‖ ≤ ∏ _σ : F →ₐ[ℚ] ℂ, B :=
          Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) (fun σ _ => hB σ)
      _ = B ^ Module.finrank ℚ F := by
          rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
  have h6 : (p : ℝ) ^ K ≤ B ^ Module.finrank ℚ F := by
    calc (p : ℝ) ^ K = ((p ^ K : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((Algebra.norm ℤ A).natAbs : ℝ) := by exact_mod_cast h3
      _ ≤ B ^ Module.finrank ℚ F := h4 ▸ h5
  exact absurd hlt (not_lt.2 h6)

/-- Module d'un produit de complexes tous de module `≤ B`. -/
theorem norm_multiset_prod_le (s : Multiset ℂ) (B : ℝ) (h : ∀ z ∈ s, ‖z‖ ≤ B) :
    ‖s.prod‖ ≤ B ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)) (norm_nonneg _)
      ((norm_nonneg a).trans (h a (Multiset.mem_cons_self a s)))

/-- **Séparation, version sans le degré du corps ambiant.** Soit `J` un idéal de `𝓞 F` dont les
entiers rationnels sont tous multiples de `N` (pour `J = 𝔓^K` avec `𝔓` non ramifié au-dessus de
`p` : `N = p^K`). Soit `A ∈ J` de degré `≤ d` sur `ℚ` (degré du polynôme minimal), dont tous les
conjugués complexes sont de module `≤ B`, avec `B ≥ 1`. Si `B^d < N`, alors `A = 0`.
Le degré de `F` n'intervient pas : seul compte le degré de `A`. -/
theorem eq_zero_of_mem_of_degree_le (A : 𝓞 F) (J : Ideal (𝓞 F)) (N : ℕ)
    (hJ : ∀ m : ℤ, (m : 𝓞 F) ∈ J → (N : ℤ) ∣ m) (hA : A ∈ J) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (A : F)‖ ≤ B) (d : ℕ) (hd : (minpoly ℤ A).natDegree ≤ d)
    (hlt : B ^ d < (N : ℝ)) : A = 0 := by
  have hint : IsIntegral ℤ A := NumberField.RingOfIntegers.isIntegral A
  have hintF : IsIntegral ℤ (A : F) := NumberField.RingOfIntegers.isIntegral_coe A
  set P := minpoly ℤ A with hP
  -- le terme constant est dans J
  have hmem : ((P.coeff 0 : ℤ) : 𝓞 F) ∈ J := by
    have h : Polynomial.aeval A (P.divX * Polynomial.X + Polynomial.C (P.coeff 0)) = 0 := by
      rw [Polynomial.divX_mul_X_add]; exact minpoly.aeval ℤ A
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    have h' : ((P.coeff 0 : ℤ) : 𝓞 F) = -(Polynomial.aeval A P.divX) * A := by
      rw [← eq_intCast (algebraMap ℤ (𝓞 F))]; linear_combination h
    rw [h']
    exact J.mul_mem_left _ hA
  have hdiv : (N : ℤ) ∣ P.coeff 0 := hJ _ hmem
  -- borne du terme constant par les conjugués
  set Pc := P.map (Int.castRingHom ℂ) with hPc
  have hmonic : Pc.Monic := (minpoly.monic hint).map _
  have hsplit : Pc.Splits := IsAlgClosed.splits _
  have hroots : ∀ z ∈ Pc.roots, ‖z‖ ≤ B := by
    intro z hz
    have hmin : (minpoly ℚ (A : F)).map (algebraMap ℚ ℂ) = Pc := by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hintF,
        NumberField.RingOfIntegers.minpoly_coe, Polynomial.map_map]
      congr 1
    have hzset : z ∈ (minpoly ℚ (A : F)).rootSet ℂ := by
      rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def,
        hmin]
      exact hz
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hzset
    obtain ⟨σ, rfl⟩ := hzset
    exact hB σ
  have hbound : ((|P.coeff 0| : ℤ) : ℝ) ≤ B ^ d := by
    have h0 : Pc.coeff 0 = ((P.coeff 0 : ℤ) : ℂ) := by
      rw [hPc, Polynomial.coeff_map, eq_intCast]
    have h1 : ‖((P.coeff 0 : ℤ) : ℂ)‖ ≤ B ^ P.natDegree := by
      rw [← h0, hsplit.coeff_zero_eq_prod_roots_of_monic hmonic, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      have hc : Multiset.card Pc.roots = P.natDegree := by
        rw [← hsplit.natDegree_eq_card_roots, hPc,
          (minpoly.monic hint).natDegree_map]
      rw [← hc]
      exact norm_multiset_prod_le _ _ hroots
    calc ((|P.coeff 0| : ℤ) : ℝ) = ‖((P.coeff 0 : ℤ) : ℂ)‖ := by
          rw [Complex.norm_intCast]; push_cast; rfl
      _ ≤ B ^ P.natDegree := h1
      _ ≤ B ^ d := pow_le_pow_right₀ hB1 hd
  have h0 : P.coeff 0 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hdiv
    have : ((|P.coeff 0| : ℤ) : ℝ) < ((N : ℤ) : ℝ) := by
      push_cast; push_cast at hbound; exact lt_of_le_of_lt hbound hlt
    exact_mod_cast this
  have hq : (minpoly ℚ (A : F)).coeff 0 = 0 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hintF,
      NumberField.RingOfIntegers.minpoly_coe, Polynomial.coeff_map, ← hP, h0, map_zero]
  have hAF : (A : F) = 0 :=
    (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral (A : F))).1 hq
  exact_mod_cast hAF

end Separation

/-! ## Inégalité de tailles utilisée dans la séparation -/

/-- Avec `K = 5(k+1)·4^k` et `p^4 > X ≥ 2` : `(2·X^k)^(4^k) < p^K`. -/
theorem size_ineq {p X k : ℕ} (hX : 2 ≤ X) (hp : X < p ^ 4) :
    (2 * X ^ k) ^ 4 ^ k < p ^ (5 * (k + 1) * 4 ^ k) := by
  have hp1 : 1 < p := by
    by_contra h
    have : p ^ 4 ≤ 1 := Nat.pow_le_one_iff (by norm_num) |>.2 (by omega)
    omega
  have h1 : 2 * X ^ k ≤ X ^ (k + 1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hX
  have h2 : X ^ (k + 1) < (p ^ 4) ^ (k + 1) := Nat.pow_lt_pow_left hp (by omega)
  have h3 : (p ^ 4) ^ (k + 1) ≤ p ^ (5 * (k + 1)) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 * X ^ k < p ^ (5 * (k + 1)) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  calc (2 * X ^ k) ^ 4 ^ k < (p ^ (5 * (k + 1))) ^ 4 ^ k :=
        Nat.pow_lt_pow_left h4 (by positivity)
    _ = p ^ (5 * (k + 1) * 4 ^ k) := by rw [← pow_mul]

/-! ## Comptage final -/

/-- Si les parties à `k` éléments de `L` prennent leurs valeurs (par `f`) dans `V`, et si chaque
valeur a au plus `r` antécédents, alors `C(|L|, k) ≤ r·|V|`. -/
theorem choose_le_of_fibers {α β : Type*} [DecidableEq α] [DecidableEq β] (L : Finset α) (k : ℕ)
    (f : Finset α → β) (V : Finset β) (hV : ∀ S ∈ L.powersetCard k, f S ∈ V) (r : ℕ)
    (hr : ∀ v ∈ V, ((L.powersetCard k).filter (fun S => f S = v)).card ≤ r) :
    L.card.choose k ≤ r * V.card := by
  rw [← Finset.card_powersetCard]
  have himg : (L.powersetCard k).image f ⊆ V := by
    intro v hv
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hv
    exact hV S hS
  calc (L.powersetCard k).card ≤ r * ((L.powersetCard k).image f).card :=
        Finset.card_le_mul_card_image _ _ (fun v hv => hr v (himg hv))
    _ ≤ r * V.card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)

/-! ## Assemblage « résidus + séparation » dans un corps de nombres -/

section Assemblage

/-- Un élément hors d'un idéal maximal `𝔓` est inversible modulo `𝔓^K`. -/
theorem isUnit_mk_pow_of_notMem {A : Type*} [CommRing A] (𝔓 : Ideal A) [h𝔓 : 𝔓.IsMaximal] (K : ℕ)
    {y : A} (hy : y ∉ 𝔓) : IsUnit (Ideal.Quotient.mk (𝔓 ^ K) y) := by
  obtain ⟨z, i, hi, hz⟩ := h𝔓.exists_inv hy
  have hnil : IsNilpotent (Ideal.Quotient.mk (𝔓 ^ K) i) :=
    ⟨K, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hi K)⟩
  have h1 : Ideal.Quotient.mk (𝔓 ^ K) z * Ideal.Quotient.mk (𝔓 ^ K) y
      = 1 - Ideal.Quotient.mk (𝔓 ^ K) i := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (𝔓 ^ K)), ← map_sub]
    congr 1
    linear_combination hz
  have h2 : IsUnit (Ideal.Quotient.mk (𝔓 ^ K) z * Ideal.Quotient.mk (𝔓 ^ K) y) := by
    rw [h1]; exact hnil.isUnit_one_sub
  exact isUnit_of_mul_isUnit_right h2

variable {F : Type*} [Field F] [NumberField F]

omit [NumberField F] in
open Classical in
/-- **Résidus + séparation + comptage, assemblés.** Soit `𝔓` un idéal maximal de `𝓞 F`,
`K ≥ 1` et `n` premier à `𝔓`. Soit une famille de « fractions » `a s / b s` (`b s ∉ 𝔓`)
avec `(a s)^n ≡ (b s)^n mod 𝔓^K`. Si une différence croisée
`a s * b t - a t * b s` qui tombe dans `𝔓^K` est nulle (séparation), et si chaque fraction est
répétée au plus `r` fois dans la famille, alors la famille a au plus `r * n` éléments. -/
theorem card_le_mul_of_pow_congr (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal]
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔓)
    {ι : Type*} (T : Finset ι) (a b : ι → 𝓞 F)
    (hb : ∀ s ∈ T, b s ∉ 𝔓)
    (hab : ∀ s ∈ T, a s ^ n - b s ^ n ∈ 𝔓 ^ K)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, a s * b t - a t * b s ∈ 𝔓 ^ K → a s * b t = a t * b s)
    (r : ℕ) (hr : ∀ s ∈ T, (T.filter (fun t => a s * b t = a t * b s)).card ≤ r) :
    T.card ≤ r * n := by
  classical
  let : Field (𝓞 F ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  let mk := Ideal.Quotient.mk (𝔓 ^ K)
  let π : (𝓞 F ⧸ 𝔓 ^ K) →+* (𝓞 F ⧸ 𝔓) := Ideal.Quotient.factor (Ideal.pow_le_self hK)
  have hunit : ∀ x : 𝓞 F ⧸ 𝔓 ^ K, π x ≠ 0 → IsUnit x := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply isUnit_mk_pow_of_notMem
    intro hy
    apply hx
    change Ideal.Quotient.factor _ (Ideal.Quotient.mk _ y) = 0
    rw [Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hy
  have hn' : ((n : ℕ) : 𝓞 F ⧸ 𝔓) ≠ 0 := by
    intro h0
    apply hn
    rw [← map_natCast (Ideal.Quotient.mk 𝔓)] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn')
  let g : ι → 𝓞 F ⧸ 𝔓 ^ K := fun s => mk (a s) * Ring.inverse (mk (b s))
  let φ : ι → 𝓞 F ⧸ 𝔓 := fun s => π (g s)
  have hinv : ∀ s ∈ T, Ring.inverse (mk (b s)) * mk (b s) = 1 := fun s hs =>
    Ring.inverse_mul_cancel _ (isUnit_mk_pow_of_notMem 𝔓 K (hb s hs))
  have hg : ∀ s ∈ T, g s ^ n = 1 := by
    intro s hs
    have e : mk (a s) ^ n = mk (b s) ^ n := by
      rw [← map_pow, ← map_pow]
      exact (Ideal.Quotient.eq).2 (hab s hs)
    change (mk (a s) * Ring.inverse (mk (b s))) ^ n = 1
    rw [mul_pow, e, ← mul_pow, mul_comm, hinv s hs, one_pow]
  -- même résidu ⇒ même fraction
  have hkey : ∀ s ∈ T, ∀ t ∈ T, φ s = φ t → a s * b t = a t * b s := by
    intro s hs t ht hst
    have hgst : g s = g t := root_unique π hunit hn' (hg s hs) (hg t ht) hst
    have hcross : mk (a s) * mk (b t) = mk (a t) * mk (b s) := by
      have h1 := hinv s hs
      have h2 := hinv t ht
      have h3 : mk (a s) * Ring.inverse (mk (b s)) = mk (a t) * Ring.inverse (mk (b t)) := hgst
      linear_combination (mk (b s) * mk (b t)) * h3 - mk (a s) * mk (b t) * h1
        + mk (a t) * mk (b s) * h2
    have hmem : a s * b t - a t * b s ∈ 𝔓 ^ K := by
      apply (Ideal.Quotient.eq).1
      simpa [mk] using hcross
    exact hsep s hs t ht hmem
  have himg : T.image φ ⊆ (Polynomial.nthRoots n (1 : 𝓞 F ⧸ 𝔓)).toFinset := by
    intro c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
    change π (g s) ∈ _
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn0, ← map_pow, hg s hs, map_one]
  have hfib : ∀ c ∈ T.image φ, (T.filter (fun t => φ t = c)).card ≤ r := by
    intro c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
    refine le_trans (Finset.card_le_card ?_) (hr s hs)
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, hkey s hs t ht.1 ht.2.symm⟩
  calc T.card ≤ r * (T.image φ).card := Finset.card_le_mul_card_image T r hfib
    _ ≤ r * n := Nat.mul_le_mul_left r <|
        (Finset.card_le_card himg).trans <|
          (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n 1)

open Classical in
/-- **Squelette du lemme des produits.** `L` : ensemble fini de lignes, chacune avec ses deux
racines `α i, β i ∈ 𝓞 F` ; `𝔓` maximal, `β i ∉ 𝔓`,
`(α i)^n ≡ (β i)^n mod 𝔓^K` ; les entiers rationnels de `𝔓^K` sont multiples de `N`
(`N = p^K` si `𝔓` est non ramifié au-dessus de `p`) ; tous les conjugués des `α i, β i` de module
`≤ c` (`c = √X` dans l'article) ; chaque différence croisée de deux produits de `k` facteurs est
de degré `≤ d` sur `ℚ` (`d = 4^k` dans l'article) ; `(2 c^(2k))^d < N` ; chaque produit de `k`
fractions `α i / β i` a au plus `r` représentations. Alors `C(|L|, k) ≤ r * n`.
Le degré de `F` (le compositum de toutes les lignes) n'intervient pas. -/
theorem choose_le_of_lines (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal]
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔓)
    {ι : Type*} (L : Finset ι) (k : ℕ) (α β : ι → 𝓞 F)
    (hβ : ∀ i ∈ L, β i ∉ 𝔓)
    (hαβ : ∀ i ∈ L, α i ^ n - β i ^ n ∈ 𝔓 ^ K)
    (N : ℕ) (hunram : ∀ m : ℤ, (m : 𝓞 F) ∈ 𝔓 ^ K → (N : ℤ) ∣ m)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (α i : F)‖ ≤ c)
    (hβ' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (β i : F)‖ ≤ c)
    (d : ℕ)
    (hdeg : ∀ S ∈ L.powersetCard k, ∀ S' ∈ L.powersetCard k,
      (minpoly ℤ ((∏ i ∈ S, α i) * (∏ i ∈ S', β i) - (∏ i ∈ S', α i) * (∏ i ∈ S, β i))).natDegree
        ≤ d)
    (hlt : (2 * c ^ (2 * k)) ^ d < (N : ℝ))
    (r : ℕ)
    (hr : ∀ S ∈ L.powersetCard k, ((L.powersetCard k).filter (fun S' =>
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i))).card ≤ r) :
    L.card.choose k ≤ r * n := by
  classical
  rw [← Finset.card_powersetCard k L]
  have hprod : ∀ (f : ι → 𝓞 F), (∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (f i : F)‖ ≤ c) →
      ∀ S ∈ L.powersetCard k, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ ((∏ i ∈ S, f i : 𝓞 F) : F)‖ ≤ c ^ k := by
    intro f hf S hS σ
    obtain ⟨hSL, hSk⟩ := Finset.mem_powersetCard.1 hS
    push_cast
    rw [map_prod, norm_prod, ← hSk, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i hi => hf i (hSL hi) σ)
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine card_le_mul_of_pow_congr 𝔓 hK hn (L.powersetCard k)
    (fun S => ∏ i ∈ S, α i) (fun S => ∏ i ∈ S, β i) ?_ ?_ ?_ r hr
  · intro S hS hmem
    obtain ⟨i, hi, hi'⟩ := (h𝔓.isPrime.prod_mem_iff).1 hmem
    exact hβ i ((Finset.mem_powersetCard.1 hS).1 hi) hi'
  · intro S hS
    apply (Ideal.Quotient.eq).1
    rw [← Finset.prod_pow, ← Finset.prod_pow, map_prod, map_prod]
    exact Finset.prod_congr rfl fun i hi =>
      (Ideal.Quotient.eq).2 (hαβ i ((Finset.mem_powersetCard.1 hS).1 hi))
  · intro S hS S' hS' hmem
    have hB1 : (1 : ℝ) ≤ 2 * c ^ (2 * k) := by
      have := one_le_pow₀ hc (n := 2 * k)
      linarith
    refine sub_eq_zero.1 (eq_zero_of_mem_of_degree_le _ (𝔓 ^ K) N hunram hmem (2 * c ^ (2 * k))
      hB1 ?_ d (hdeg S hS S' hS') hlt)
    intro σ
    have e : c ^ (2 * k) = c ^ k * c ^ k := by rw [two_mul, pow_add]
    have h1 := hprod α hα' S hS σ
    have h2 := hprod β hβ' S' hS' σ
    have h3 := hprod α hα' S' hS' σ
    have h4 := hprod β hβ' S hS σ
    have hck : 0 ≤ c ^ k := pow_nonneg hc0 k
    push_cast
    rw [map_sub, map_mul, map_mul]
    calc _ ≤ ‖σ ((∏ i ∈ S, α i : 𝓞 F) : F) * σ ((∏ i ∈ S', β i : 𝓞 F) : F)‖
          + ‖σ ((∏ i ∈ S', α i : 𝓞 F) : F) * σ ((∏ i ∈ S, β i : 𝓞 F) : F)‖ := by
          push_cast; exact norm_sub_le _ _
      _ ≤ c ^ k * c ^ k + c ^ k * c ^ k := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul h1 h2 (norm_nonneg _) hck)
            (mul_le_mul h3 h4 (norm_nonneg _) hck)
      _ = 2 * c ^ (2 * k) := by rw [e]; ring

end Assemblage

/-! ## Étape « choix des places » : un choix garde au moins la moyenne -/

/-- **Lemme de moyenne.** `Ω` : ensemble fini (non vide) des choix ; `E i` : choix pour lesquels
la ligne `i` est gardée. Alors un choix `ω` garde au moins `∑ |E i| / |Ω|` lignes. -/
theorem exists_choice_card_ge {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (s : Finset ι) (E : ι → Finset Ω) :
    ∃ ω : Ω, ∑ i ∈ s, (E i).card ≤ Fintype.card Ω * (s.filter (fun i => ω ∈ E i)).card := by
  classical
  obtain ⟨ω, -, hω⟩ := Finset.exists_max_image (univ : Finset Ω)
    (fun ω => (s.filter (fun i => ω ∈ E i)).card) univ_nonempty
  refine ⟨ω, ?_⟩
  calc ∑ i ∈ s, (E i).card = ∑ i ∈ s, ∑ ω' : Ω, (if ω' ∈ E i then 1 else 0) := by simp
    _ = ∑ ω' : Ω, ∑ i ∈ s, (if ω' ∈ E i then 1 else 0) := Finset.sum_comm
    _ = ∑ ω' : Ω, (s.filter (fun i => ω' ∈ E i)).card := by simp only [Finset.card_filter]
    _ ≤ (univ : Finset Ω).card • (s.filter (fun i => ω ∈ E i)).card :=
        Finset.sum_le_card_nsmul _ _ _ (fun ω' _ => hω ω' (mem_univ _))
    _ = Fintype.card Ω * (s.filter (fun i => ω ∈ E i)).card := by simp

/-! ## Étape « comptage des représentations » : lemme des signes -/

/-- **Lemme des signes.** Soit `v l` des valuations (morphismes vers un groupe ordonné) telles que
`v l (γ j) ≥ 1` (« positif ») pour tout `l` et tout `j ∈ S`, et telles que chaque `γ j` ait une
valuation `> 1`. Si l'on inverse les facteurs d'une partie `T ⊆ S` sans changer le produit, alors
`T` est vide : un automorphisme qui fixe le produit fixe chaque facteur. -/
theorem inverted_set_empty {G H ι Λ : Type*} [CommGroup G] [CommGroup H] [LinearOrder H]
    [IsOrderedMonoid H] [DecidableEq ι] (v : Λ → G →* H) (γ : ι → G) (S T : Finset ι)
    (hnn : ∀ l, ∀ j ∈ S, 1 ≤ v l (γ j)) (hpos : ∀ j ∈ S, ∃ l, 1 < v l (γ j)) (hT : T ⊆ S)
    (h : ∏ j ∈ S, (if j ∈ T then (γ j)⁻¹ else γ j) = ∏ j ∈ S, γ j) : T = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hne
  obtain ⟨l, hl⟩ := hpos i (hT hi)
  have h' := congrArg (v l) h
  rw [map_prod, map_prod] at h'
  have hlt : ∏ j ∈ S, v l (if j ∈ T then (γ j)⁻¹ else γ j) < ∏ j ∈ S, v l (γ j) := by
    apply Finset.prod_lt_prod
    · intro j hj
      split_ifs
      · rw [map_inv]; exact (inv_le_one.2 (hnn l j hj)).trans (hnn l j hj)
      · exact le_rfl
    · exact ⟨i, hT hi, by rw [ite_eq_left hi, map_inv]; exact (inv_lt_one.2 hl).trans hl⟩
  exact hlt.ne h'

/-! ## Branchement sur les lignes quadratiques : degré `≤ 4^k` et lien avec `U_n` -/

section Degre

variable {F : Type*} [Field F] [NumberField F]

/-- Le compositum de `|S|` corps de degré `≤ 2` est de degré `≤ 2^|S|`. -/
theorem finrank_sup_le_two_pow {ι : Type*} (E : ι → IntermediateField ℚ F) (S : Finset ι)
    (hE : ∀ i ∈ S, Module.finrank ℚ (E i) ≤ 2) :
    Module.finrank ℚ ↥(S.sup E) ≤ 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero]
    exact IntermediateField.finrank_bot.le
  | insert i S hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, pow_succ']
    exact (IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul (hE i (Finset.mem_insert_self i S))
        (ih fun j hj => hE j (Finset.mem_insert_of_mem hj)))

/-- Un entier de `F` qui vit dans un sous-corps `G` est de degré `≤ [G:ℚ]`. -/
theorem natDegree_minpoly_le_of_mem (A : 𝓞 F) (G : IntermediateField ℚ F) (hA : (A : F) ∈ G) :
    (minpoly ℤ A).natDegree ≤ Module.finrank ℚ G := by
  have hintF := NumberField.RingOfIntegers.isIntegral_coe A
  have h1 : (minpoly ℚ (A : F)).natDegree = (minpoly ℤ A).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hintF,
      NumberField.RingOfIntegers.minpoly_coe,
      (minpoly.monic (NumberField.RingOfIntegers.isIntegral A)).natDegree_map]
  rw [← h1, ← IntermediateField.minpoly_eq (⟨(A : F), hA⟩ : G)]
  exact minpoly.natDegree_le _

open Classical in
/-- **Squelette pour des lignes quadratiques.** Comme `choose_le_of_lines`, mais l'hypothèse de
degré est démontrée : si chaque ligne `i` a ses racines `α i, β i` dans un sous-corps `E i` de
degré `≤ 2`, les différences croisées sont de degré `≤ 4^k`. Il reste en hypothèse :
`(α i)^n ≡ (β i)^n mod 𝔓^K`, les entiers rationnels de `𝔓^K` multiples de `N`, la taille
`(2 c^(2k))^(4^k) < N`, et la borne `r` sur le nombre de représentations. -/
theorem choose_le_of_quadratic_lines (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal]
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔓)
    {ι : Type*} (L : Finset ι) (k : ℕ) (α β : ι → 𝓞 F)
    (E : ι → IntermediateField ℚ F) (hE : ∀ i ∈ L, Module.finrank ℚ (E i) ≤ 2)
    (hαE : ∀ i ∈ L, (α i : F) ∈ E i) (hβE : ∀ i ∈ L, (β i : F) ∈ E i)
    (hβ : ∀ i ∈ L, β i ∉ 𝔓)
    (hαβ : ∀ i ∈ L, α i ^ n - β i ^ n ∈ 𝔓 ^ K)
    (N : ℕ) (hunram : ∀ m : ℤ, (m : 𝓞 F) ∈ 𝔓 ^ K → (N : ℤ) ∣ m)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (α i : F)‖ ≤ c)
    (hβ' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (β i : F)‖ ≤ c)
    (hlt : (2 * c ^ (2 * k)) ^ 4 ^ k < (N : ℝ))
    (r : ℕ)
    (hr : ∀ S ∈ L.powersetCard k, ((L.powersetCard k).filter (fun S' =>
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i))).card ≤ r) :
    L.card.choose k ≤ r * n := by
  refine choose_le_of_lines 𝔓 hK hn L k α β hβ hαβ N hunram c hc hα' hβ' (4 ^ k) ?_ hlt r hr
  intro S hS S' hS'
  obtain ⟨hSL, hSk⟩ := Finset.mem_powersetCard.1 hS
  obtain ⟨hSL', hSk'⟩ := Finset.mem_powersetCard.1 hS'
  have hsub : S ∪ S' ⊆ L := Finset.union_subset hSL hSL'
  set G := (S ∪ S').sup E with hG
  have hle : ∀ i ∈ S ∪ S', E i ≤ G := fun i hi => Finset.le_sup (f := E) hi
  have hmemα : ∀ T ⊆ S ∪ S', ((∏ i ∈ T, α i : 𝓞 F) : F) ∈ G := by
    intro T hT
    push_cast
    exact prod_mem fun i hi => hle i (hT hi) (hαE i (hsub (hT hi)))
  have hmemβ : ∀ T ⊆ S ∪ S', ((∏ i ∈ T, β i : 𝓞 F) : F) ∈ G := by
    intro T hT
    push_cast
    exact prod_mem fun i hi => hle i (hT hi) (hβE i (hsub (hT hi)))
  have hA : (((∏ i ∈ S, α i) * (∏ i ∈ S', β i) - (∏ i ∈ S', α i) * (∏ i ∈ S, β i) : 𝓞 F) : F)
      ∈ G := by
    have h := G.sub_mem
      (G.mul_mem (hmemα S Finset.subset_union_left) (hmemβ S' Finset.subset_union_right))
      (G.mul_mem (hmemα S' Finset.subset_union_right) (hmemβ S Finset.subset_union_left))
    simpa using h
  refine (natDegree_minpoly_le_of_mem _ G hA).trans ?_
  refine (finrank_sup_le_two_pow E (S ∪ S') fun i hi => hE i (hsub hi)).trans ?_
  have hcard : (S ∪ S').card ≤ 2 * k := by
    have := Finset.card_union_le S S'
    omega
  calc 2 ^ (S ∪ S').card ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) hcard
    _ = 4 ^ k := by rw [pow_mul]; norm_num

end Degre

/-- **Lien avec la suite de Lucas.** Dans un anneau commutatif, si `a + b = P`, `a b = Q` et si
`M` divise l'entier `U_n(P, Q)`, alors `a^n - b^n` est dans tout idéal contenant `M`.
(Avec `M = p^K` et un idéal contenant `p^K`, par exemple `𝔓^K` si `p ∈ 𝔓`.) -/
theorem pow_sub_pow_mem_of_dvd_U {A : Type*} [CommRing A] (J : Ideal A) (P Q : ℤ) (a b : A)
    (hP : a + b = (P : A)) (hQ : a * b = (Q : A)) (n : ℕ) (M : ℤ)
    (hM : (M : A) ∈ J) (hdvd : M ∣ Atlas.LucasWieferich.U P Q n) : a ^ n - b ^ n ∈ J := by
  obtain ⟨t, ht⟩ := hdvd
  rw [← Atlas.LucasWieferich.binet, hP, hQ]
  have : Atlas.LucasWieferich.U (P : A) (Q : A) n = (M : A) * (t : A) := by
    have := Atlas.LucasWieferich.map_U (Int.castRingHom A) P Q n
    simp only [eq_intCast] at this
    rw [← this, ht]; push_cast; rfl
  rw [this]
  exact J.mul_mem_left _ (J.mul_mem_right _ hM)

open Classical in
/-- **Squelette pour des lignes de Lucas.** `L` : lignes `(P i, Q i)` entières, de racines
`α i, β i ∈ 𝓞 F` (`α i + β i = P i`, `α i β i = Q i`) dans un sous-corps `E i` de degré `≤ 2`.
Si `p^K` divise `U_n(P i, Q i)` pour toute ligne, si `𝔓` est maximal au-dessus de `p`,
`n ∉ 𝔓`, `β i ∉ 𝔓`, si `𝔓^K ∩ ℤ ⊆ p^K ℤ` (non-ramification), si les conjugués sont de module
`≤ c`, si `(2 c^(2k))^(4^k) < p^K` et si chaque produit a au plus `r` représentations, alors
`C(|L|, k) ≤ r * n`. -/
theorem choose_le_of_lucas_lines {F : Type*} [Field F] [NumberField F]
    (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp𝔓 : (p : 𝓞 F) ∈ 𝔓)
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔓)
    {ι : Type*} (L : Finset ι) (k : ℕ) (P Q : ι → ℤ) (α β : ι → 𝓞 F)
    (hP : ∀ i ∈ L, α i + β i = (P i : 𝓞 F)) (hQ : ∀ i ∈ L, α i * β i = (Q i : 𝓞 F))
    (hU : ∀ i ∈ L, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U (P i) (Q i) n)
    (E : ι → IntermediateField ℚ F) (hE : ∀ i ∈ L, Module.finrank ℚ (E i) ≤ 2)
    (hαE : ∀ i ∈ L, (α i : F) ∈ E i) (hβE : ∀ i ∈ L, (β i : F) ∈ E i)
    (hβ : ∀ i ∈ L, β i ∉ 𝔓)
    (hunram : ∀ m : ℤ, (m : 𝓞 F) ∈ 𝔓 ^ K → ((p ^ K : ℕ) : ℤ) ∣ m)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (α i : F)‖ ≤ c)
    (hβ' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (β i : F)‖ ≤ c)
    (hlt : (2 * c ^ (2 * k)) ^ 4 ^ k < ((p ^ K : ℕ) : ℝ))
    (r : ℕ)
    (hr : ∀ S ∈ L.powersetCard k, ((L.powersetCard k).filter (fun S' =>
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i))).card ≤ r) :
    L.card.choose k ≤ r * n := by
  refine choose_le_of_quadratic_lines 𝔓 hK hn L k α β E hE hαE hβE hβ ?_ (p ^ K) hunram c hc
    hα' hβ' hlt r hr
  intro i hi
  refine pow_sub_pow_mem_of_dvd_U (𝔓 ^ K) (P i) (Q i) (α i) (β i) (hP i hi) (hQ i hi) n
    ((p : ℤ) ^ K) ?_ (hU i hi)
  have := Ideal.pow_mem_pow hp𝔓 K
  simpa using this

/-! ## Non-ramification : si `p ∉ 𝔓²`, les entiers de `𝔓^K` sont multiples de `p^K` -/

section NonRamification

variable {F : Type*} [Field F] [NumberField F]

omit [NumberField F] in
/-- Un entier rationnel premier à `p` n'est pas dans un idéal propre contenant `p`. -/
theorem natCast_notMem_of_coprime (𝔓 : Ideal (𝓞 F)) (h𝔓 : 𝔓 ≠ ⊤) {p u : ℕ}
    (hp𝔓 : (p : 𝓞 F) ∈ 𝔓) (hcop : Nat.Coprime u p) : (u : 𝓞 F) ∉ 𝔓 := by
  intro hu
  obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : ((x * u + y * p : ℤ) : 𝓞 F) = 1 := by rw [hxy]; simp
  push_cast at h1
  apply h𝔓
  rw [Ideal.eq_top_iff_one, ← h1]
  exact 𝔓.add_mem (𝔓.mul_mem_left _ hu) (𝔓.mul_mem_left _ hp𝔓)

/-- **Non-ramification.** Soit `𝔓` un idéal maximal de `𝓞 F` contenant le premier `p`, avec
`p ∉ 𝔓²` (indice de ramification `1`). Alors tout entier rationnel de `𝔓^K` est multiple
de `p^K`. -/
theorem pow_dvd_of_mem_pow (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hp𝔓 : (p : 𝓞 F) ∈ 𝔓) (hp2 : (p : 𝓞 F) ∉ 𝔓 ^ 2) (K : ℕ) (m : ℤ)
    (hm : (m : 𝓞 F) ∈ 𝔓 ^ K) : ((p ^ K : ℕ) : ℤ) ∣ m := by
  classical
  by_cases hm0 : m = 0
  · simp [hm0]
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbot : 𝔓 ≠ ⊥ := by
    intro h; apply hp0; rw [h] at hp𝔓; exact (Submodule.mem_bot _).1 hp𝔓
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨𝔓, h𝔓.isPrime, hbot⟩
  -- valuation de p : exactement exp (-1)
  have hvp0 : v.intValuation (p : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ hp0
  have hvp : WithZero.log (v.intValuation (p : 𝓞 F)) = -1 := by
    have h1 : v.intValuation (p : 𝓞 F) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
      (v.intValuation_le_pow_iff_mem _ 1).2 (by rw [pow_one]; exact hp𝔓)
    have h2 : ¬ v.intValuation (p : 𝓞 F) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) :=
      fun h => hp2 ((v.intValuation_le_pow_iff_mem _ 2).1 h)
    rw [← WithZero.log_le_iff_le_exp hvp0] at h1 h2
    push_cast at h1 h2
    omega
  -- décomposition |m| = p^a u
  obtain ⟨a, u, hu, hmu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hm0) p
    hp.one_lt.ne'
  have hcop : Nat.Coprime u p := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))
  have hu0 : (u : 𝓞 F) ≠ 0 := by
    intro h; apply hm0
    have : u = 0 := by exact_mod_cast h
    rw [← Int.natAbs_eq_zero, hmu, this, mul_zero]
  have hvu : v.intValuation (u : 𝓞 F) = 1 :=
    (v.intValuation_eq_one_iff_mem_primeCompl _).2
      (natCast_notMem_of_coprime 𝔓 h𝔓.ne_top hp𝔓 hcop)
  have hvm : v.intValuation (m : 𝓞 F) = v.intValuation (p : 𝓞 F) ^ a := by
    have : ((m.natAbs : ℤ) : 𝓞 F) = (p : 𝓞 F) ^ a * (u : 𝓞 F) := by
      rw [hmu]; push_cast; ring
    rcases Int.natAbs_eq m with h | h
    · rw [h, this, map_mul, map_pow, hvu, mul_one]
    · rw [h, Int.cast_neg, Valuation.map_neg, this, map_mul, map_pow, hvu, mul_one]
  have hle : v.intValuation (m : 𝓞 F) ≤ WithZero.exp (-(K : ℤ)) :=
    (v.intValuation_le_pow_iff_mem _ K).2 hm
  rw [hvm, ← WithZero.log_le_iff_le_exp (pow_ne_zero _ hvp0), WithZero.log_pow, hvp] at hle
  simp only [smul_neg, nsmul_eq_mul, mul_one] at hle
  have hKa : K ≤ a := by omega
  have : p ^ K ∣ m.natAbs := by
    rw [hmu]; exact (Nat.pow_dvd_pow p hKa).mul_right u
  exact Int.natCast_dvd.2 this

end NonRamification

open Classical in
/-- **Squelette sur des lignes de Lucas, non-ramification démontrée.** Comme
`choose_le_of_lucas_lines`, avec l'hypothèse `𝔓^K ∩ ℤ ⊆ p^K ℤ` remplacée par `p ∉ 𝔓²`
(indice de ramification `1`). Seule hypothèse arithmétique restante : la borne `r` sur le nombre
de représentations d'un produit. -/
theorem choose_le_of_lucas_lines_unramified {F : Type*} [Field F] [NumberField F]
    (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime) (hp𝔓 : (p : 𝓞 F) ∈ 𝔓)
    (hp2 : (p : 𝓞 F) ∉ 𝔓 ^ 2)
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔓)
    {ι : Type*} (L : Finset ι) (k : ℕ) (P Q : ι → ℤ) (α β : ι → 𝓞 F)
    (hP : ∀ i ∈ L, α i + β i = (P i : 𝓞 F)) (hQ : ∀ i ∈ L, α i * β i = (Q i : 𝓞 F))
    (hU : ∀ i ∈ L, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U (P i) (Q i) n)
    (E : ι → IntermediateField ℚ F) (hE : ∀ i ∈ L, Module.finrank ℚ (E i) ≤ 2)
    (hαE : ∀ i ∈ L, (α i : F) ∈ E i) (hβE : ∀ i ∈ L, (β i : F) ∈ E i)
    (hβ : ∀ i ∈ L, β i ∉ 𝔓)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (α i : F)‖ ≤ c)
    (hβ' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (β i : F)‖ ≤ c)
    (hlt : (2 * c ^ (2 * k)) ^ 4 ^ k < ((p ^ K : ℕ) : ℝ))
    (r : ℕ)
    (hr : ∀ S ∈ L.powersetCard k, ((L.powersetCard k).filter (fun S' =>
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i))).card ≤ r) :
    L.card.choose k ≤ r * n :=
  choose_le_of_lucas_lines 𝔓 hp𝔓 hK hn L k P Q α β hP hQ hU E hE hαE hβE hβ
    (fun m hm => pow_dvd_of_mem_pow 𝔓 hp hp𝔓 hp2 K m hm) c hc hα' hβ' hlt r hr

set_option linter.deprecated false in
/-- **De Dedekind à `p ∉ 𝔓²`.** Si le premier `p` ne divise pas le discriminant de `F`, alors
`p ∉ 𝔓²` pour tout idéal maximal `𝔓` contenant `p`. (Via le théorème de Mathlib
« `p ∤ disc` ⇔ `p` non ramifié ».) -/
theorem notMem_sq_of_not_dvd_discr {F : Type*} [Field F] [NumberField F]
    (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime) (hp𝔓 : (p : 𝓞 F) ∈ 𝔓)
    (hdisc : ¬ (p : ℤ) ∣ NumberField.discr F) : (p : 𝓞 F) ∉ 𝔓 ^ 2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp𝔓' : ((p : ℤ) : 𝓞 F) ∈ 𝔓 := by simpa using hp𝔓
  have hU : Algebra.IsUnramifiedAt ℤ 𝔓 :=
    (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hpZ).1 hdisc 𝔓 h𝔓.isPrime hp𝔓'
  let p₀ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : p₀.IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).2 hpZ
  have : 𝔓.LiesOver p₀ := (Ideal.liesOver_span_iff h𝔓.ne_top hpZ).2 hp𝔓'
  let := Localization.AtPrime.algebraOfLiesOver p₀ 𝔓
  have hmap := ((Algebra.isUnramifiedAt_iff_map_eq ℤ p₀ 𝔓).1 hU).2
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbot : 𝔓 ≠ ⊥ := by
    intro h; apply hp0; rw [h] at hp𝔓; exact (Submodule.mem_bot _).1 hp𝔓
  have hspan : p₀.map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
    simp [p₀, Ideal.map_span]
  have hle : p₀.map (algebraMap ℤ (𝓞 F)) ≤ 𝔓 := by
    rw [hspan, Ideal.span_le, Set.singleton_subset_iff]; exact hp𝔓
  have he : Ideal.ramificationIdx' p₀ 𝔓 = 1 := (Ideal.IsDedekindDomain.ramificationIdx'_eq_one_iff hbot hle).2 hmap
  have hn2 : ¬ p₀.map (algebraMap ℤ (𝓞 F)) ≤ 𝔓 ^ 2 := by
    intro h; exact (Ideal.ramificationIdx'_ne_one_iff hle).2 h he
  intro hp2
  apply hn2
  rw [hspan, Ideal.span_le, Set.singleton_subset_iff]; exact hp2

open Classical in
/-- **Squelette sur des lignes de Lucas, version « discriminant ».** Comme
`choose_le_of_lucas_lines_unramified`, avec `p ∉ 𝔓²` remplacé par `p ∤ disc F`. -/
theorem choose_le_of_lucas_lines_disc {F : Type*} [Field F] [NumberField F]
    (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime) (hp𝔓 : (p : 𝓞 F) ∈ 𝔓)
    (hdisc : ¬ (p : ℤ) ∣ NumberField.discr F)
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔓)
    {ι : Type*} (L : Finset ι) (k : ℕ) (P Q : ι → ℤ) (α β : ι → 𝓞 F)
    (hP : ∀ i ∈ L, α i + β i = (P i : 𝓞 F)) (hQ : ∀ i ∈ L, α i * β i = (Q i : 𝓞 F))
    (hU : ∀ i ∈ L, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U (P i) (Q i) n)
    (E : ι → IntermediateField ℚ F) (hE : ∀ i ∈ L, Module.finrank ℚ (E i) ≤ 2)
    (hαE : ∀ i ∈ L, (α i : F) ∈ E i) (hβE : ∀ i ∈ L, (β i : F) ∈ E i)
    (hβ : ∀ i ∈ L, β i ∉ 𝔓)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (α i : F)‖ ≤ c)
    (hβ' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (β i : F)‖ ≤ c)
    (hlt : (2 * c ^ (2 * k)) ^ 4 ^ k < ((p ^ K : ℕ) : ℝ))
    (r : ℕ)
    (hr : ∀ S ∈ L.powersetCard k, ((L.powersetCard k).filter (fun S' =>
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i))).card ≤ r) :
    L.card.choose k ≤ r * n :=
  choose_le_of_lucas_lines_unramified 𝔓 hp hp𝔓 (notMem_sq_of_not_dvd_discr 𝔓 hp hp𝔓 hdisc)
    hK hn L k P Q α β hP hQ hU E hE hαE hβE hβ c hc hα' hβ' hlt r hr

/-! ## Passage final : du choix des places à une borne sur le nombre de lignes -/

/-- **Moyenne quantitative.** Si chaque ligne est gardée par au moins une fraction `2^(-w)` des
choix, un choix garde au moins `M / 2^w` lignes. -/
theorem exists_choice_card_mul_ge {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (s : Finset ι) (E : ι → Finset Ω) (w : ℕ)
    (hE : ∀ i ∈ s, Fintype.card Ω ≤ 2 ^ w * (E i).card) :
    ∃ ω : Ω, s.card ≤ 2 ^ w * (s.filter (fun i => ω ∈ E i)).card := by
  classical
  obtain ⟨ω, hω⟩ := exists_choice_card_ge s E
  refine ⟨ω, ?_⟩
  have hpos : 0 < Fintype.card Ω := Fintype.card_pos
  have h1 : Fintype.card Ω * s.card ≤ 2 ^ w * ∑ i ∈ s, (E i).card := by
    rw [Finset.mul_sum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hE
  have h2 : Fintype.card Ω * s.card ≤ Fintype.card Ω * (2 ^ w * (s.filter (fun i => ω ∈ E i)).card) := by
    calc Fintype.card Ω * s.card ≤ 2 ^ w * ∑ i ∈ s, (E i).card := h1
      _ ≤ 2 ^ w * (Fintype.card Ω * (s.filter (fun i => ω ∈ E i)).card) :=
          Nat.mul_le_mul_left _ hω
      _ = Fintype.card Ω * (2 ^ w * (s.filter (fun i => ω ∈ E i)).card) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hpos

/-- **Du binomial à une puissance.** Si `C(M, k) ≤ R`, alors `(M + 1 - k)^k ≤ k! · R`,
c'est-à-dire `M ≤ k - 1 + (k! R)^(1/k)`. -/
theorem pow_le_of_choose_le (M k R : ℕ) (h : M.choose k ≤ R) :
    (M + 1 - k) ^ k ≤ k.factorial * R := by
  have h1 : (((M + 1 - k : ℕ) ^ k : ℕ) : ℚ) / k.factorial ≤ (M.choose k : ℚ) := by
    exact_mod_cast Nat.pow_le_choose (α := ℚ) k M
  have hf : (0 : ℚ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h1
  have h2 : (((M + 1 - k : ℕ) ^ k : ℕ) : ℚ) ≤ (k.factorial * R : ℕ) := by
    push_cast
    calc ((M + 1 - k : ℕ) : ℚ) ^ k ≤ (M.choose k : ℚ) * k.factorial := by exact_mod_cast h1
      _ ≤ (R : ℚ) * k.factorial := by gcongr
      _ = k.factorial * R := by ring
  exact_mod_cast h2

/-- **Passage final, abstrait.** `s` : les `M` lignes ; `Ω` : les choix de places ; `E i` : les
choix qui gardent la ligne `i`, au moins une fraction `2^(-w)` de `Ω` ; pour chaque choix, les
lignes gardées vérifient `C(M', k) ≤ R` (c'est la conclusion du squelette, avec `R = r n`).
Alors il existe `M'` avec `M ≤ 2^w M'` et `(M' + 1 - k)^k ≤ k! R`. -/
theorem card_bound_of_choices {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (s : Finset ι) (E : ι → Finset Ω) (w k R : ℕ)
    (hE : ∀ i ∈ s, Fintype.card Ω ≤ 2 ^ w * (E i).card)
    (hkept : ∀ ω : Ω, ((s.filter (fun i => ω ∈ E i)).card).choose k ≤ R) :
    ∃ M' : ℕ, s.card ≤ 2 ^ w * M' ∧ (M' + 1 - k) ^ k ≤ k.factorial * R := by
  classical
  obtain ⟨ω, hω⟩ := exists_choice_card_mul_ge s E w hE
  exact ⟨_, hω, pow_le_of_choose_le _ k R (hkept ω)⟩

/-! ## Sans hypothèse de ramification : travailler modulo `𝔓^(eK)` -/

/-- **Ramification quelconque.** Soit `𝔓` maximal contenant le premier `p`. Il existe `e ≥ 1`
(l'indice de ramification) tel que, pour tout `K`, `p^K ∈ 𝔓^(eK)` et tout entier rationnel de
`𝔓^(eK)` est multiple de `p^K`. -/
theorem exists_ramification_index {F : Type*} [Field F] [NumberField F]
    (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime) (hp𝔓 : (p : 𝓞 F) ∈ 𝔓) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ K : ℕ, ((p : 𝓞 F) ^ K ∈ 𝔓 ^ (e * K) ∧
      ∀ m : ℤ, (m : 𝓞 F) ∈ 𝔓 ^ (e * K) → ((p ^ K : ℕ) : ℤ) ∣ m) := by
  classical
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbot : 𝔓 ≠ ⊥ := by
    intro h; apply hp0; rw [h] at hp𝔓; exact (Submodule.mem_bot _).1 hp𝔓
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨𝔓, h𝔓.isPrime, hbot⟩
  have hvp0 : v.intValuation (p : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ hp0
  set ℓ := WithZero.log (v.intValuation (p : 𝓞 F)) with hℓ
  have hℓ1 : ℓ ≤ -1 := by
    have h1 : v.intValuation (p : 𝓞 F) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
      (v.intValuation_le_pow_iff_mem _ 1).2 (by rw [pow_one]; exact hp𝔓)
    rw [← WithZero.log_le_iff_le_exp hvp0] at h1
    push_cast at h1; exact h1
  refine ⟨(-ℓ).toNat, by omega, fun K => ⟨?_, ?_⟩⟩
  · -- p^K ∈ 𝔓^(eK)
    rw [← v.intValuation_le_pow_iff_mem, map_pow,
      ← WithZero.log_le_iff_le_exp (pow_ne_zero _ hvp0), WithZero.log_pow, ← hℓ]
    push_cast
    simp only [nsmul_eq_mul]
    have : ((-ℓ).toNat : ℤ) = -ℓ := Int.toNat_of_nonneg (by omega)
    rw [this]; nlinarith
  · intro m hm
    by_cases hm0 : m = 0
    · simp [hm0]
    obtain ⟨a, u, hu, hmu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hm0) p
      hp.one_lt.ne'
    have hcop : Nat.Coprime u p := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))
    have hvu : v.intValuation (u : 𝓞 F) = 1 :=
      (v.intValuation_eq_one_iff_mem_primeCompl _).2
        (natCast_notMem_of_coprime 𝔓 h𝔓.ne_top hp𝔓 hcop)
    have hvm : v.intValuation (m : 𝓞 F) = v.intValuation (p : 𝓞 F) ^ a := by
      have : ((m.natAbs : ℤ) : 𝓞 F) = (p : 𝓞 F) ^ a * (u : 𝓞 F) := by
        rw [hmu]; push_cast; ring
      rcases Int.natAbs_eq m with h | h
      · rw [h, this, map_mul, map_pow, hvu, mul_one]
      · rw [h, Int.cast_neg, Valuation.map_neg, this, map_mul, map_pow, hvu, mul_one]
    have hle := (v.intValuation_le_pow_iff_mem _ _).2 hm
    rw [hvm, ← WithZero.log_le_iff_le_exp (pow_ne_zero _ hvp0), WithZero.log_pow, ← hℓ] at hle
    simp only [nsmul_eq_mul] at hle
    push_cast at hle
    have : ((-ℓ).toNat : ℤ) = -ℓ := Int.toNat_of_nonneg (by omega)
    rw [this] at hle
    have hKa : K ≤ a := by
      by_contra hlt
      push Not at hlt
      have : (a : ℤ) * ℓ > -ℓ * K * (-1) * (-1) := by nlinarith
      nlinarith
    have : p ^ K ∣ m.natAbs := by
      rw [hmu]; exact (Nat.pow_dvd_pow p hKa).mul_right u
    exact Int.natCast_dvd.2 this

open Classical in
/-- **Squelette sur des lignes de Lucas, sans hypothèse de ramification.** Mêmes données que
`choose_le_of_lucas_lines`, mais la condition de taille est `(2 c^(2k))^(4^k) < p^K` et aucune
hypothèse sur la ramification de `p` dans `F` n'est faite : on travaille modulo `𝔓^(eK)`. -/
theorem choose_le_of_lucas_lines_any {F : Type*} [Field F] [NumberField F]
    (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime) (hp𝔓 : (p : 𝓞 F) ∈ 𝔓)
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔓)
    {ι : Type*} (L : Finset ι) (k : ℕ) (P Q : ι → ℤ) (α β : ι → 𝓞 F)
    (hP : ∀ i ∈ L, α i + β i = (P i : 𝓞 F)) (hQ : ∀ i ∈ L, α i * β i = (Q i : 𝓞 F))
    (hU : ∀ i ∈ L, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U (P i) (Q i) n)
    (E : ι → IntermediateField ℚ F) (hE : ∀ i ∈ L, Module.finrank ℚ (E i) ≤ 2)
    (hαE : ∀ i ∈ L, (α i : F) ∈ E i) (hβE : ∀ i ∈ L, (β i : F) ∈ E i)
    (hβ : ∀ i ∈ L, β i ∉ 𝔓)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (α i : F)‖ ≤ c)
    (hβ' : ∀ i ∈ L, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (β i : F)‖ ≤ c)
    (hlt : (2 * c ^ (2 * k)) ^ 4 ^ k < ((p ^ K : ℕ) : ℝ))
    (r : ℕ)
    (hr : ∀ S ∈ L.powersetCard k, ((L.powersetCard k).filter (fun S' =>
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i))).card ≤ r) :
    L.card.choose k ≤ r * n := by
  obtain ⟨e, he, hram⟩ := exists_ramification_index 𝔓 hp hp𝔓
  have hK' : e * K ≠ 0 := Nat.mul_ne_zero (by omega) hK
  refine choose_le_of_quadratic_lines 𝔓 hK' hn L k α β E hE hαE hβE hβ ?_ (p ^ K)
    (hram K).2 c hc hα' hβ' hlt r hr
  intro i hi
  refine pow_sub_pow_mem_of_dvd_U (𝔓 ^ (e * K)) (P i) (Q i) (α i) (β i) (hP i hi) (hQ i hi) n
    ((p : ℤ) ^ K) ?_ (hU i hi)
  simpa using (hram K).1

/-! ## Borne `r`, premier maillon : un produit détermine `N = ∏ Q_i` -/

/-- **Les valuations déterminent `N`.** `γ i` : éléments d'un groupe commutatif ; pour chaque
premier `ℓ`, `v ℓ` est une valuation (morphisme vers `Multiplicative ℤ`) et
`v ℓ (γ i) = e ℓ · v_ℓ(Q i)` avec `e ℓ > 0` (places choisies au-dessus de `ℓ`, lignes gardées).
Alors deux parties `S, S'` de même produit `∏ γ` ont le même `∏ Q`. -/
theorem prod_Q_eq_of_prod_eq {G ι : Type*} [CommGroup G] (v : ℕ → G →* Multiplicative ℤ)
    (e : ℕ → ℕ) (γ : ι → G) (Q : ι → ℕ) (T : Finset ι)
    (hQ : ∀ i ∈ T, Q i ≠ 0) (he : ∀ ℓ, ℓ.Prime → 0 < e ℓ)
    (hv : ∀ ℓ, ℓ.Prime → ∀ i ∈ T,
      Multiplicative.toAdd (v ℓ (γ i)) = (e ℓ : ℤ) * (Q i).factorization ℓ)
    (S S' : Finset ι) (hS : S ⊆ T) (hS' : S' ⊆ T)
    (h : ∏ i ∈ S, γ i = ∏ i ∈ S', γ i) : ∏ i ∈ S, Q i = ∏ i ∈ S', Q i := by
  have hne : ∀ U ⊆ T, ∏ i ∈ U, Q i ≠ 0 := fun U hU =>
    Finset.prod_ne_zero_iff.2 fun i hi => hQ i (hU hi)
  have key : ∀ ℓ, ℓ.Prime → ∀ U ⊆ T,
      Multiplicative.toAdd (v ℓ (∏ i ∈ U, γ i)) = (e ℓ : ℤ) * (∏ i ∈ U, Q i).factorization ℓ := by
    intro ℓ hℓ U hU
    rw [map_prod, toAdd_prod, Nat.factorization_prod fun i hi => hQ i (hU hi)]
    rw [FunLike.coe_sum, Finset.sum_apply, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => hv ℓ hℓ i (hU hi)
  apply Nat.eq_of_factorization_eq (hne S hS) (hne S' hS')
  intro ℓ
  by_cases hℓ : ℓ.Prime
  · have h1 := key ℓ hℓ S hS
    have h2 := key ℓ hℓ S' hS'
    rw [h] at h1
    have h3 : (e ℓ : ℤ) * (∏ i ∈ S, Q i).factorization ℓ
        = (e ℓ : ℤ) * (∏ i ∈ S', Q i).factorization ℓ := h1.symm.trans h2
    have he' : (e ℓ : ℤ) ≠ 0 := by have := he ℓ hℓ; omega
    exact_mod_cast mul_left_cancel₀ he' h3
  · simp [Nat.factorization_eq_zero_of_not_prime _ hℓ]

open Classical in
/-- Conséquence pour le squelette : le nombre de représentations d'un produit est au plus le
nombre de parties de même `N = ∏ Q_i`. -/
theorem card_same_prod_le {G ι : Type*} [CommGroup G] (v : ℕ → G →* Multiplicative ℤ)
    (e : ℕ → ℕ) (γ : ι → G) (Q : ι → ℕ) (T : Finset ι)
    (hQ : ∀ i ∈ T, Q i ≠ 0) (he : ∀ ℓ, ℓ.Prime → 0 < e ℓ)
    (hv : ∀ ℓ, ℓ.Prime → ∀ i ∈ T,
      Multiplicative.toAdd (v ℓ (γ i)) = (e ℓ : ℤ) * (Q i).factorization ℓ)
    (k : ℕ) (S : Finset ι) (hS : S ⊆ T) :
    ((T.powersetCard k).filter (fun S' => ∏ i ∈ S, γ i = ∏ i ∈ S', γ i)).card ≤
      ((T.powersetCard k).filter (fun S' => ∏ i ∈ S', Q i = ∏ i ∈ S, Q i)).card := by
  apply Finset.card_le_card
  intro S' hS'
  rw [Finset.mem_filter] at hS' ⊢
  exact ⟨hS'.1, (prod_Q_eq_of_prod_eq v e γ Q T hQ he hv S S' hS
    (Finset.mem_powersetCard.1 hS'.1).1 hS'.2).symm⟩

/-! ## Borne `r`, deuxième maillon : au plus 6 unités dans un corps quadratique imaginaire -/

/-- Si `φ(n) ≤ 2` (et `n > 0`), alors `n ≤ 6`. -/
theorem le_six_of_totient_le_two {n : ℕ} (hn : 0 < n) (h : n.totient ≤ 2) : n ≤ 6 := by
  have hpos : 0 < n.totient := Nat.totient_pos.2 hn
  -- tout premier divisant n vaut 2 ou 3
  have hprime : ∀ q, q.Prime → q ∣ n → q = 2 ∨ q = 3 := by
    intro q hq hqn
    have h1 : q.totient ∣ n.totient := Nat.totient_dvd_of_dvd hqn
    rw [Nat.totient_prime hq] at h1
    have h2 : q - 1 ≤ 2 := (Nat.le_of_dvd hpos h1).trans h
    have := hq.two_le
    have hq3 : q ≤ 3 := by omega
    interval_cases q <;> simp_all
  have h8 : ¬ 8 ∣ n := by
    intro h8
    have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h8)
    have e : Nat.totient 8 = 4 := by decide
    omega
  have h9 : ¬ 9 ∣ n := by
    intro h9
    have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h9)
    have e : Nat.totient 9 = 6 := by decide
    omega
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have ha : a ≤ 2 := by
    by_contra ha
    apply h8
    exact Dvd.dvd.mul_right (show 8 ∣ 2 ^ a from
      (pow_dvd_pow 2 (by omega : 3 ≤ a))) _
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨b, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
  have hb : b ≤ 1 := by
    by_contra hb
    apply h9
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (show 9 ∣ 3 ^ b from
      (pow_dvd_pow 3 (by omega : 2 ≤ b))) _) _
  have hm'1 : m' = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hne
    rcases hprime q hq (Dvd.dvd.mul_left (Dvd.dvd.mul_left hqm _) _) with rfl | rfl
    · exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 (Dvd.dvd.mul_left hqm _))
    · exact hm' hqm
  subst hm'1
  interval_cases a <;> interval_cases b <;> simp_all; (revert h; decide)

open NumberField NumberField.InfinitePlace NumberField.Units in
/-- **Unités d'un corps quadratique imaginaire.** Si `[F:ℚ] = 2` et si `F` n'a pas de place
réelle, toute unité est une racine de l'unité, et il y a au plus `6` unités. -/
theorem card_units_le_six {F : Type*} [Field F] [NumberField F]
    (h2 : Module.finrank ℚ F = 2) (hreal : nrRealPlaces F = 0) :
    Nat.card (𝓞 F)ˣ ≤ 6 := by
  classical
  -- une seule place, complexe
  have hc : nrComplexPlaces F = 1 := by
    have := card_add_two_mul_card_eq_rank F; omega
  have hcard : Fintype.card (InfinitePlace F) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hreal, hc]
  obtain ⟨w0, hw0⟩ := Fintype.card_eq_one_iff.1 hcard
  have hnotreal : ∀ w : InfinitePlace F, ¬ IsReal w := by
    intro w hw
    have : 0 < nrRealPlaces F := Fintype.card_pos_iff.2 ⟨⟨w, hw⟩⟩
    omega
  -- toute unité est de torsion
  have htors : ∀ u : (𝓞 F)ˣ, u ∈ torsion F := by
    intro u
    rw [mem_torsion]
    intro w
    rw [hw0 w]
    have hprod := prod_eq_abs_norm (u : F)
    rw [Units.norm, Fintype.prod_eq_single w0 (fun w hw => absurd (hw0 w) hw)] at hprod
    have hm : mult w0 = 2 := by simp [mult, hnotreal w0]
    rw [hm] at hprod
    have hpos := (pos_at_place u w0).le
    have h1 : w0 ((algebraMap (𝓞 F) F) ↑u) ^ 2 = 1 := by exact_mod_cast hprod
    exact (pow_eq_one_iff_of_nonneg hpos (n := 2) (by norm_num)).1 h1
  have htop : torsion F = ⊤ := eq_top_iff.2 fun u _ => htors u
  have hcardT : Nat.card (𝓞 F)ˣ = torsionOrder F := by
    rw [torsionOrder, htop]; exact (Nat.card_congr (Subgroup.topEquiv).toEquiv).symm
  rw [hcardT]
  -- un générateur de la torsion est une racine primitive d'ordre torsionOrder
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := torsion F)
  have hord : orderOf g = torsionOrder F := orderOf_eq_card_of_forall_mem_zpowers hg
  have hprim : IsPrimitiveRoot ((g : (𝓞 F)ˣ) : F) (torsionOrder F) := by
    rw [IsPrimitiveRoot.coe_coe_iff, ← hord]
    rw [← Subgroup.orderOf_coe g]
    exact IsPrimitiveRoot.orderOf _
  have hT : 0 < torsionOrder F := torsionOrder_pos F
  have hdeg : (Nat.totient (torsionOrder F)) ≤ 2 := by
    rw [← Polynomial.natDegree_cyclotomic (torsionOrder F) ℚ,
      Polynomial.cyclotomic_eq_minpoly_rat hprim hT, ← h2]
    exact minpoly.natDegree_le _
  exact le_six_of_totient_le_two hT hdeg

section Generateurs

open NumberField NumberField.InfinitePlace NumberField.Units

/-- Dans un corps quadratique imaginaire, toute unité est de torsion ; le groupe des unités est
donc fini. -/
theorem finite_units_of_imag_quadratic {F : Type*} [Field F] [NumberField F]
    (h2 : Module.finrank ℚ F = 2) (hreal : nrRealPlaces F = 0) : Finite (𝓞 F)ˣ := by
  classical
  have hc : nrComplexPlaces F = 1 := by
    have := card_add_two_mul_card_eq_rank F; omega
  have hcard : Fintype.card (InfinitePlace F) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hreal, hc]
  obtain ⟨w0, hw0⟩ := Fintype.card_eq_one_iff.1 hcard
  have hnotreal : ∀ w : InfinitePlace F, ¬ IsReal w := by
    intro w hw
    have : 0 < nrRealPlaces F := Fintype.card_pos_iff.2 ⟨⟨w, hw⟩⟩
    omega
  have htors : ∀ u : (𝓞 F)ˣ, u ∈ torsion F := by
    intro u
    rw [mem_torsion]
    intro w
    rw [hw0 w]
    have hprod := prod_eq_abs_norm (u : F)
    rw [Units.norm, Fintype.prod_eq_single w0 (fun w hw => absurd (hw0 w) hw)] at hprod
    have hm : mult w0 = 2 := by simp [mult, hnotreal w0]
    rw [hm] at hprod
    have hpos := (pos_at_place u w0).le
    have h1 : w0 ((algebraMap (𝓞 F) F) ↑u) ^ 2 = 1 := by exact_mod_cast hprod
    exact (pow_eq_one_iff_of_nonneg hpos (n := 2) (by norm_num)).1 h1
  have htop : torsion F = ⊤ := eq_top_iff.2 fun u _ => htors u
  have : Finite (⊤ : Subgroup (𝓞 F)ˣ) := htop ▸ (inferInstance : Finite (torsion F))
  exact Finite.of_equiv _ (Subgroup.topEquiv).toEquiv

/-- **Générateurs d'un idéal principal.** Dans un corps quadratique imaginaire, un idéal a au
plus `6` générateurs : `α_i` est déterminé par l'idéal `(α_i)` à l'une d'au plus six unités près. -/
theorem ncard_generators_le_six {F : Type*} [Field F] [NumberField F]
    (h2 : Module.finrank ℚ F = 2) (hreal : nrRealPlaces F = 0) (I : Ideal (𝓞 F)) :
    {x : 𝓞 F | Ideal.span {x} = I}.ncard ≤ 6 := by
  classical
  have := finite_units_of_imag_quadratic h2 hreal
  rcases Set.eq_empty_or_nonempty {x : 𝓞 F | Ideal.span {x} = I} with he | ⟨x0, hx0⟩
  · rw [he, Set.ncard_empty]; omega
  have hsub : {x : 𝓞 F | Ideal.span {x} = I} ⊆
      (fun u : (𝓞 F)ˣ => x0 * (u : 𝓞 F)) '' Set.univ := by
    intro x hx
    have hx0' : Ideal.span {x0} = I := hx0
    have hass : Associated x0 x := Ideal.span_singleton_eq_span_singleton.1 (hx0'.trans hx.symm)
    obtain ⟨u, hu⟩ := hass
    exact ⟨u, Set.mem_univ _, hu⟩
  calc {x : 𝓞 F | Ideal.span {x} = I}.ncard
      ≤ ((fun u : (𝓞 F)ˣ => x0 * (u : 𝓞 F)) '' Set.univ).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Set.univ : Set (𝓞 F)ˣ).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = Nat.card (𝓞 F)ˣ := Set.ncard_univ _
    _ ≤ 6 := card_units_le_six h2 hreal

end Generateurs

/-! ## Borne `r`, troisième maillon : places au-dessus des premiers de `Q` -/

/-- **Copremiers.** Si `α + β = P`, `α β = Q` avec `P, Q` premiers entre eux, aucun idéal premier
ne contient à la fois `α` et `β`. -/
theorem not_both_mem {R : Type*} [CommRing R] (𝔩 : Ideal R) (h𝔩 : 𝔩 ≠ ⊤) (P Q : ℤ)
    (hPQ : IsCoprime P Q) (α β : R) (hP : α + β = (P : R)) (hQ : α * β = (Q : R)) :
    ¬ (α ∈ 𝔩 ∧ β ∈ 𝔩) := by
  rintro ⟨hα, hβ⟩
  obtain ⟨a, b, hab⟩ := hPQ
  apply h𝔩
  rw [Ideal.eq_top_iff_one]
  have h1 : ((a * P + b * Q : ℤ) : R) = 1 := by rw [hab]; simp
  push_cast at h1
  rw [← h1, ← hP, ← hQ]
  exact 𝔩.add_mem (𝔩.mul_mem_left _ (𝔩.add_mem hα hβ)) (𝔩.mul_mem_left _ (𝔩.mul_mem_right _ hα))

/-- **Valuation en une place qui évite `β`.** Si `β ∉ 𝔩`, la valuation `𝔩`-adique de `α` est
celle de `Q`. -/
theorem intValuation_eq_of_notMem {F : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (Q : ℤ) (α β : 𝓞 F)
    (hQ : α * β = (Q : 𝓞 F)) (hβ : β ∉ v.asIdeal) :
    v.intValuation α = v.intValuation (Q : 𝓞 F) := by
  have h1 : v.intValuation β = 1 :=
    (v.intValuation_eq_one_iff_mem_primeCompl _).2 hβ
  rw [← hQ, map_mul, h1, mul_one]

/-- **Moitié des places (combinatoire).** `S` : ensemble fini (les premiers au-dessus de `ℓ`) ;
`f` envoie `S` dans `S` injectivement (l'action d'un automorphisme) ; `A x ↔ B (f x)` (`f` envoie
« `α ∈ x` » sur « `β ∈ f x` ») ; `A` et `B` jamais vrais ensemble (copremiers). Alors au moins la
moitié des éléments de `S` vérifient `¬ B`. -/
theorem card_le_two_mul_card_not {X : Type*} [DecidableEq X] (S : Finset X) (f : X → X)
    (hf : ∀ x ∈ S, f x ∈ S) (hinj : Set.InjOn f S) (A B : X → Prop) [DecidablePred A]
    [DecidablePred B] (hAB : ∀ x ∈ S, A x ↔ B (f x)) (hdisj : ∀ x ∈ S, ¬ (A x ∧ B x)) :
    S.card ≤ 2 * (S.filter (fun x => ¬ B x)).card := by
  have hsurj : S.image f = S :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact hf x hx)
      (by rw [Finset.card_image_of_injOn hinj])
  -- |{B}| = |{A}|
  have hBA : (S.filter B).card = (S.filter A).card := by
    have : S.filter B = (S.filter A).image f := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hy, hBy⟩
        rw [← hsurj] at hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨x, ⟨hx, (hAB x hx).2 hBy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hAx⟩, rfl⟩
        exact ⟨hf x hx, (hAB x hx).1 hAx⟩
    rw [this, Finset.card_image_of_injOn (hinj.mono (by
      intro x hx; exact (Finset.mem_filter.1 hx).1))]
  -- {A} ⊆ {¬ B}
  have hsub : (S.filter A).card ≤ (S.filter (fun x => ¬ B x)).card :=
    Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, fun hB => hdisj x hx.1 ⟨hx.2, hB⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) B
  omega

/-- **Fraction `2^(-ω)` (produit de choix).** Les choix de places sont les familles
`(𝔩_ℓ)_ℓ` avec `𝔩_ℓ ∈ S ℓ` ; une ligne est gardée si `𝔩_ℓ ∈ G ℓ` pour chaque `ℓ ∈ D` (les premiers
de `Q`). Si `|S ℓ| ≤ 2 |G ℓ|` pour `ℓ ∈ D`, alors une fraction au moins `2^(-|D|)` des choix garde
la ligne. -/
theorem card_piFinset_le_two_pow_mul {Λ X : Type*} [Fintype Λ] [DecidableEq Λ] [DecidableEq X]
    (S G : Λ → Finset X) (D : Finset Λ) (hG : ∀ ℓ ∈ D, (S ℓ).card ≤ 2 * (G ℓ).card) :
    (Fintype.piFinset S).card ≤
      2 ^ D.card * (Fintype.piFinset (fun ℓ => if ℓ ∈ D then G ℓ else S ℓ)).card := by
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  have h1 : ∀ ℓ, (S ℓ).card ≤
      (if ℓ ∈ D then 2 else 1) * (if ℓ ∈ D then G ℓ else S ℓ).card := by
    intro ℓ
    by_cases h : ℓ ∈ D
    · simp only [h, ite_true]; exact hG ℓ h
    · simp [h]
  calc ∏ ℓ, (S ℓ).card ≤ ∏ ℓ, ((if ℓ ∈ D then 2 else 1) * (if ℓ ∈ D then G ℓ else S ℓ).card) :=
        Finset.prod_le_prod fun ℓ _ => h1 ℓ
    _ = (∏ ℓ, (if ℓ ∈ D then 2 else 1)) * ∏ ℓ, (if ℓ ∈ D then G ℓ else S ℓ).card :=
        Finset.prod_mul_distrib
    _ = 2 ^ D.card * ∏ ℓ, (if ℓ ∈ D then G ℓ else S ℓ).card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-! ## Places : branchement sur un automorphisme -/

open Classical in
/-- **Moitié des places (anneau).** `σ` : automorphisme de l'anneau `R` avec `σ α = β` ; `S` :
les idéaux maximaux contenant `ℓ` (supposés en nombre fini) ; `α, β` jamais tous deux dans un
même `𝔩 ∈ S`. Alors au moins la moitié des `𝔩 ∈ S` évitent `β`. -/
theorem card_primes_le_two_mul_avoid {R : Type*} [CommRing R] (σ : R ≃+* R) (α β : R)
    (hσ : σ α = β) (ℓ : ℕ) (S : Finset (Ideal R))
    (hS : ∀ 𝔩, 𝔩 ∈ S ↔ 𝔩.IsMaximal ∧ (ℓ : R) ∈ 𝔩)
    (hdisj : ∀ 𝔩 ∈ S, ¬ (α ∈ 𝔩 ∧ β ∈ 𝔩)) :
    S.card ≤ 2 * (S.filter (fun 𝔩 => β ∉ 𝔩)).card := by
  classical
  let f : Ideal R → Ideal R := fun 𝔩 => Ideal.comap (σ.symm : R →+* R) 𝔩
  have hsymm : σ.symm β = α := by rw [← hσ]; simp
  refine card_le_two_mul_card_not S f ?_ ?_ (fun 𝔩 => α ∈ 𝔩) (fun 𝔩 => β ∈ 𝔩) ?_ hdisj
  · intro 𝔩 h𝔩
    obtain ⟨hmax, hℓ⟩ := (hS 𝔩).1 h𝔩
    refine (hS _).2 ⟨?_, ?_⟩
    · exact (Ideal.isMaximal_comap_iff_of_bijective _ σ.symm.bijective).2 hmax
    · show σ.symm (ℓ : R) ∈ 𝔩
      rw [map_natCast]; exact hℓ
  · intro 𝔩 _ 𝔩' _ h
    have h' := congrArg (Ideal.comap (σ : R →+* R)) h
    simp only [f, Ideal.comap_comap] at h'
    have e : (σ.symm : R →+* R).comp (σ : R →+* R) = RingHom.id R := by
      ext x; simp
    rwa [e, Ideal.comap_id, Ideal.comap_id] at h'
  · intro 𝔩 _
    show α ∈ 𝔩 ↔ σ.symm β ∈ 𝔩
    rw [hsymm]

/-- **Existence de l'automorphisme.** Dans un corps de nombres galoisien `F`, si `α + β = P`,
`α β = Q` (rationnels) et `α ∉ ℚ`, il existe `σ ∈ Gal(F/ℚ)` avec `σ α = β`. -/
theorem exists_algEquiv_swap {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F]
    (P Q : ℚ) (α β : F) (hP : α + β = algebraMap ℚ F P) (hQ : α * β = algebraMap ℚ F Q)
    (hirr : α ∉ (algebraMap ℚ F).range) : ∃ σ : F ≃ₐ[ℚ] F, σ α = β := by
  classical
  open Polynomial in
  let f : ℚ[X] := X ^ 2 - C P * X + C Q
  have hfmon : f.Monic := by
    simp only [f]; monicity!
  have hfdeg : f.natDegree = 2 := by
    simp only [f]; compute_degree!
  have hroot : ∀ x : F, (x = α ∨ x = β) → Polynomial.aeval x f = 0 := by
    rintro x (rfl | rfl)
    · simp only [f, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination x * hP - hQ
    · simp only [f, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination x * hP - hQ
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hdvd : minpoly ℚ α ∣ f := minpoly.dvd ℚ α (hroot α (Or.inl rfl))
  have h2 : 2 ≤ (minpoly ℚ α).natDegree := (minpoly.two_le_natDegree_iff hint).2 hirr
  have heq : f = minpoly ℚ α :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hfmon hdvd (by omega)
  have hβ : Polynomial.aeval β (minpoly ℚ α) = 0 := by
    rw [← heq]; exact hroot β (Or.inr rfl)
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic α) hβ
  exact ⟨σ, hσ⟩

open Classical in
/-- **Moitié des places, version corps de nombres.** `F` galoisien, `α, β ∈ 𝓞 F` racines de
`X² − P X + Q` avec `P, Q` entiers premiers entre eux et `α ∉ ℚ`. Pour tout premier `ℓ`, au moins
la moitié des idéaux maximaux de `𝓞 F` au-dessus de `ℓ` évitent `β`. -/
theorem card_primes_le_two_mul_avoid_of_lucas {F : Type*} [Field F] [NumberField F]
    [IsGalois ℚ F] (P Q : ℤ) (hPQ : IsCoprime P Q) (α β : 𝓞 F)
    (hP : α + β = (P : 𝓞 F)) (hQ : α * β = (Q : 𝓞 F))
    (hirr : (α : F) ∉ (algebraMap ℚ F).range) (ℓ : ℕ) (S : Finset (Ideal (𝓞 F)))
    (hS : ∀ 𝔩, 𝔩 ∈ S ↔ 𝔩.IsMaximal ∧ (ℓ : 𝓞 F) ∈ 𝔩) :
    S.card ≤ 2 * (S.filter (fun 𝔩 => β ∉ 𝔩)).card := by
  have hPF : (α : F) + (β : F) = algebraMap ℚ F P := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hP; simpa using this
  have hQF : (α : F) * (β : F) = algebraMap ℚ F Q := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hQ; simpa using this
  obtain ⟨σ, hσ⟩ := exists_algEquiv_swap (P : ℚ) (Q : ℚ) (α : F) (β : F) hPF hQF hirr
  let τ : 𝓞 F ≃+* 𝓞 F := NumberField.RingOfIntegers.mapRingEquiv (σ : F ≃+* F)
  have hτ : τ α = β := by
    apply NumberField.RingOfIntegers.ext
    simp [τ, hσ]
  exact card_primes_le_two_mul_avoid τ α β hτ ℓ S hS
    (fun 𝔩 h𝔩 => not_both_mem 𝔩 ((hS 𝔩).1 h𝔩).1.ne_top P Q hPQ α β hP hQ)

/-! ## Assemblage des places -/

section AssemblagePlaces

variable {F : Type*} [Field F] [NumberField F]

/-- `v_𝔩(n) = v_𝔩(q)^(v_q(n))` pour un entier `n ≠ 0` et `𝔩` au-dessus du premier `q`. -/
theorem intValuation_natCast_eq_pow (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {q : ℕ}
    (hq : q.Prime) (hqv : (q : 𝓞 F) ∈ v.asIdeal) {n : ℕ} (hn : n ≠ 0) :
    v.intValuation (n : 𝓞 F) = v.intValuation (q : 𝓞 F) ^ (n.factorization q) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have hcop : Nat.Coprime (n / q ^ n.factorization q) q :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2 (Nat.not_dvd_ordCompl hq hn))
  have hu : v.intValuation ((n / q ^ n.factorization q : ℕ) : 𝓞 F) = 1 :=
    (v.intValuation_eq_one_iff_mem_primeCompl _).2
      (natCast_notMem_of_coprime v.asIdeal v.isPrime.ne_top hqv hcop)
  conv_lhs => rw [← hsplit]
  push_cast
  rw [map_mul, map_pow, hu, mul_one]

/-- `v_q(n)` se lit sur `v_𝔩(n)` : deux entiers non nuls de même valuation `𝔩`-adique ont même
exposant de `q`. -/
theorem factorization_eq_of_intValuation_eq (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    {q : ℕ} (hq : q.Prime) (hqv : (q : 𝓞 F) ∈ v.asIdeal) {n n' : ℕ} (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : v.intValuation (n : 𝓞 F) = v.intValuation (n' : 𝓞 F)) :
    n.factorization q = n'.factorization q := by
  rw [intValuation_natCast_eq_pow v hq hqv hn, intValuation_natCast_eq_pow v hq hqv hn'] at h
  have hq0 : (q : 𝓞 F) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hv0 : v.intValuation (q : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ hq0
  have hlt : WithZero.log (v.intValuation (q : 𝓞 F)) ≤ -1 := by
    have h1 : v.intValuation (q : 𝓞 F) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
      (v.intValuation_le_pow_iff_mem _ 1).2 (by rw [pow_one]; exact hqv)
    rw [← WithZero.log_le_iff_le_exp hv0] at h1
    push_cast at h1; exact h1
  have h2 := congrArg WithZero.log h
  rw [WithZero.log_pow, WithZero.log_pow] at h2
  simp only [nsmul_eq_mul] at h2
  have : ((n.factorization q : ℕ) : ℤ) = (n'.factorization q : ℕ) := by
    have hne : WithZero.log (v.intValuation (q : 𝓞 F)) ≠ 0 := by omega
    exact mul_right_cancel₀ hne h2
  exact_mod_cast this

/-- **Lignes gardées : même produit ⇒ même `N`.** `ω ℓ` : un idéal maximal au-dessus de chaque
premier `ℓ ∈ Λ` ; lignes `α i β i = Q i` avec `β i ∉ ω ℓ` pour tout `ℓ ∈ Λ` (lignes gardées) ;
tout premier divisant un `Q i` est dans `Λ`. Si
`(∏_S α)(∏_{S'} β) = (∏_{S'} α)(∏_S β)`, alors `∏_S Q = ∏_{S'} Q`. -/
theorem prod_Q_eq_of_cross_eq {ι : Type*} (Λ : Finset ℕ) (ω : ℕ → Ideal (𝓞 F))
    (hω : ∀ ℓ ∈ Λ, ℓ.Prime ∧ (ω ℓ).IsMaximal ∧ (ℓ : 𝓞 F) ∈ ω ℓ)
    (T : Finset ι) (α β ε : ι → 𝓞 F) (Q : ι → ℕ) (hQ0 : ∀ i ∈ T, Q i ≠ 0)
    (hε : ∀ i ∈ T, IsUnit (ε i)) (hQ : ∀ i ∈ T, α i * β i = ε i * (Q i : 𝓞 F))
    (hβ : ∀ i ∈ T, ∀ ℓ ∈ Λ, β i ∉ ω ℓ)
    (hΛ : ∀ i ∈ T, ∀ q, q.Prime → q ∣ Q i → q ∈ Λ)
    (S S' : Finset ι) (hS : S ⊆ T) (hS' : S' ⊆ T)
    (h : (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i)) :
    ∏ i ∈ S, Q i = ∏ i ∈ S', Q i := by
  have hne : ∀ U ⊆ T, ∏ i ∈ U, Q i ≠ 0 := fun U hU =>
    Finset.prod_ne_zero_iff.2 fun i hi => hQ0 i (hU hi)
  apply Nat.eq_of_factorization_eq (hne S hS) (hne S' hS')
  intro q
  by_cases hqΛ : q ∈ Λ
  · obtain ⟨hq, hmax, hqω⟩ := hω q hqΛ
    have hbot : ω q ≠ ⊥ := by
      intro hb; rw [hb] at hqω
      exact (by exact_mod_cast hq.ne_zero : (q : 𝓞 F) ≠ 0) ((Submodule.mem_bot _).1 hqω)
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨ω q, hmax.isPrime, hbot⟩
    have hvβ : ∀ U ⊆ T, v.intValuation (∏ i ∈ U, β i) = 1 := by
      intro U hU
      rw [map_prod]
      exact Finset.prod_eq_one fun i hi =>
        (v.intValuation_eq_one_iff_mem_primeCompl _).2 (hβ i (hU hi) q hqΛ)
    have hvα : ∀ U ⊆ T, v.intValuation (∏ i ∈ U, α i) =
        v.intValuation ((∏ i ∈ U, Q i : ℕ) : 𝓞 F) := by
      intro U hU
      push_cast
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have h1 : v.intValuation (β i) = 1 :=
        (v.intValuation_eq_one_iff_mem_primeCompl _).2 (hβ i (hU hi) q hqΛ)
      have h2 : v.intValuation (ε i) = 1 :=
        (v.intValuation_eq_one_iff_mem_primeCompl _).2 fun hm =>
          v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (hε i (hU hi)))
      have h3 := congrArg v.intValuation (hQ i (hU hi))
      rw [map_mul, map_mul, h1, h2, mul_one, one_mul] at h3
      exact h3
    have hv := congrArg v.intValuation h
    rw [map_mul, map_mul, hvβ S hS, hvβ S' hS', mul_one, mul_one, hvα S hS, hvα S' hS'] at hv
    exact factorization_eq_of_intValuation_eq v hq hqω (hne S hS) (hne S' hS') hv
  · have hz : ∀ U ⊆ T, (∏ i ∈ U, Q i).factorization q = 0 := by
      intro U hU
      by_cases hq : q.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        obtain ⟨i, hi, hqi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hdvd
        exact hqΛ (hΛ i (hU hi) q hq hqi)
      · exact Nat.factorization_eq_zero_of_not_prime _ hq
    rw [hz S hS, hz S' hS']

/-- Version `Finset` du choix par la moyenne : si chaque `E i ⊆ U` occupe au moins une
fraction `2^(−w)` de `U`, un même `ω ∈ U` est dans au moins `|s| / 2^w` des `E i`. -/
theorem exists_mem_choice_card_mul_ge {Ω ι : Type*} [DecidableEq Ω] (U : Finset Ω)
    (hU : U.Nonempty) (s : Finset ι) (E : ι → Finset Ω) (w : ℕ) (hEU : ∀ i ∈ s, E i ⊆ U)
    (hE : ∀ i ∈ s, U.card ≤ 2 ^ w * (E i).card) :
    ∃ ω ∈ U, s.card ≤ 2 ^ w * (s.filter (fun i => ω ∈ E i)).card := by
  have : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  obtain ⟨ω, hω⟩ := exists_choice_card_mul_ge (Ω := U) s (fun i => (E i).subtype (· ∈ U)) w
    (fun i hi => by
      rw [Fintype.card_coe, Finset.card_subtype, Finset.filter_true_of_mem (hEU i hi)]
      exact hE i hi)
  refine ⟨ω, ω.2, ?_⟩
  simpa [Finset.mem_subtype] using hω

/-- Un entier premier n'est pas inversible dans `𝓞 F`. -/
theorem natCast_not_isUnit {q : ℕ} (hq : q.Prime) : ¬ IsUnit (q : 𝓞 F) := by
  intro h
  have h1 := h.map (Algebra.norm ℤ (S := 𝓞 F))
  have h2 : Algebra.norm ℤ ((q : ℤ) : 𝓞 F) = (q : ℤ) ^ Module.finrank ℤ (𝓞 F) := by
    rw [← Algebra.norm_algebraMap (S := 𝓞 F)]; rfl
  push_cast at h2
  rw [h2, isUnit_pow_iff (NumberField.RingOfIntegers.rank F ▸ Module.finrank_pos.ne')] at h1
  · rw [Int.isUnit_iff] at h1
    have := hq.two_le
    omega

/-- **Choix des places, assemblé.** `F` galoisien, lignes de Lucas `T` (`α i + β i = P i`,
`α i β i = Q i`, `P i, Q i` premiers entre eux, `α i` irrationnel), `Λ` un ensemble fini de
premiers contenant tous les facteurs premiers des `Q i`, `S ℓ` les idéaux maximaux au-dessus de
`ℓ`. Il existe un idéal maximal `ω ℓ ∋ ℓ` pour chaque `ℓ ∈ Λ` et une partie `T' ⊆ T` de
taille `≥ |T| / 2^w`, où `w` majore le nombre de facteurs premiers de chaque `Q i`, sur laquelle
deux produits croisés égaux ont même `N = ∏ Q`. -/
theorem exists_places_same_N {ι : Type*} [IsGalois ℚ F] (Λ : Finset ℕ)
    (hΛp : ∀ ℓ ∈ Λ, ℓ.Prime) (Sl : ℕ → Finset (Ideal (𝓞 F)))
    (hSl : ∀ ℓ ∈ Λ, ∀ 𝔩, 𝔩 ∈ Sl ℓ ↔ 𝔩.IsMaximal ∧ (ℓ : 𝓞 F) ∈ 𝔩)
    (T : Finset ι) (P Q : ι → ℤ) (α β : ι → 𝓞 F) (hPQ : ∀ i ∈ T, IsCoprime (P i) (Q i))
    (hP : ∀ i ∈ T, α i + β i = (P i : 𝓞 F)) (hQ : ∀ i ∈ T, α i * β i = (Q i : 𝓞 F))
    (hirr : ∀ i ∈ T, ((α i : 𝓞 F) : F) ∉ (algebraMap ℚ F).range)
    (hQ0 : ∀ i ∈ T, Q i ≠ 0)
    (hΛ : ∀ i ∈ T, ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q i → q ∈ Λ)
    (w : ℕ) (hw : ∀ i ∈ T, (Λ.filter (fun ℓ : ℕ => (ℓ : ℤ) ∣ Q i)).card ≤ w) :
    ∃ ω : ℕ → Ideal (𝓞 F), (∀ ℓ ∈ Λ, (ω ℓ).IsMaximal ∧ (ℓ : 𝓞 F) ∈ ω ℓ) ∧
      ∃ T' ⊆ T, T.card ≤ 2 ^ w * T'.card ∧ (∀ i ∈ T', ∀ ℓ ∈ Λ, β i ∉ ω ℓ) ∧
        ∀ S ⊆ T', ∀ S' ⊆ T',
          (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i) →
            ∏ i ∈ S, (Q i).natAbs = ∏ i ∈ S', (Q i).natAbs := by
  classical
  -- espace des choix : une place au-dessus de chaque `ℓ ∈ Λ`
  let SΛ : Λ → Finset (Ideal (𝓞 F)) := fun ℓ => Sl ℓ
  let U := Fintype.piFinset SΛ
  let E : ι → Finset (Λ → Ideal (𝓞 F)) := fun i =>
    Fintype.piFinset (fun ℓ => (SΛ ℓ).filter (fun 𝔩 => β i ∉ 𝔩))
  have hne : ∀ ℓ : Λ, (SΛ ℓ).Nonempty := by
    intro ℓ
    obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {((ℓ : ℕ) : 𝓞 F)})
      (by rw [Ne, Ideal.span_singleton_eq_top]; exact natCast_not_isUnit (hΛp ℓ ℓ.2))
    exact ⟨𝔪, (hSl ℓ ℓ.2 𝔪).2 ⟨hm, hle (Ideal.subset_span rfl)⟩⟩
  have hUne : U.Nonempty := Fintype.piFinset_nonempty.2 hne
  have hEU : ∀ i ∈ T, E i ⊆ U := fun i _ =>
    Fintype.piFinset_subset _ _ fun ℓ => Finset.filter_subset _ _
  have hE : ∀ i ∈ T, U.card ≤ 2 ^ w * (E i).card := by
    intro i hi
    let D : Finset Λ := Finset.univ.filter (fun ℓ => ((ℓ : ℕ) : ℤ) ∣ Q i)
    have h := card_piFinset_le_two_pow_mul SΛ (fun ℓ => (SΛ ℓ).filter (fun 𝔩 => β i ∉ 𝔩))
      D (fun ℓ _ => card_primes_le_two_mul_avoid_of_lucas (P i) (Q i) (hPQ i hi)
        (α i) (β i) (hP i hi) (hQ i hi) (hirr i hi) ℓ (SΛ ℓ) (hSl ℓ ℓ.2))
    -- hors de `D`, `β` n'est dans aucune place : `ℓ ∤ Q`
    have hfun : (fun ℓ => if ℓ ∈ D then (SΛ ℓ).filter (fun 𝔩 => β i ∉ 𝔩) else SΛ ℓ) =
        fun ℓ => (SΛ ℓ).filter (fun 𝔩 => β i ∉ 𝔩) := by
      funext ℓ
      split_ifs with hℓD
      · rfl
      · symm
        refine Finset.filter_true_of_mem fun 𝔩 h𝔩 hβ𝔩 => ?_
        obtain ⟨hmax, hℓ𝔩⟩ := (hSl ℓ ℓ.2 𝔩).1 h𝔩
        have hndvd : ¬ ((ℓ : ℕ) : ℤ) ∣ Q i := by
          simpa [D] using hℓD
        obtain ⟨u, v, huv⟩ :=
          ((Nat.prime_iff_prime_int.mp (hΛp ℓ ℓ.2)).coprime_iff_not_dvd).2 hndvd
        have hQ𝔩 : ((Q i : ℤ) : 𝓞 F) ∈ 𝔩 := by
          rw [← hQ i hi]; exact Ideal.mul_mem_left _ _ hβ𝔩
        have h1 : ((u * ((ℓ : ℕ) : ℤ) + v * Q i : ℤ) : 𝓞 F) ∈ 𝔩 := by
          push_cast
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hℓ𝔩) (Ideal.mul_mem_left _ _ hQ𝔩)
        rw [huv, Int.cast_one] at h1
        exact hmax.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    rw [hfun] at h
    have hD : D.card ≤ w := by
      refine le_trans ?_ (hw i hi)
      refine Finset.card_le_card_of_injOn (fun ℓ => (ℓ : ℕ)) (fun ℓ hℓ => ?_)
        (fun a _ b _ hab => Subtype.ext hab)
      simp only [D, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hℓ
      exact Finset.mem_filter.2 ⟨ℓ.2, hℓ⟩
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hD))
  obtain ⟨c, hcU, hc⟩ := exists_mem_choice_card_mul_ge U hUne T E w hEU hE
  have hcmem : ∀ ℓ : Λ, c ℓ ∈ SΛ ℓ := Fintype.mem_piFinset.1 hcU
  let ω : ℕ → Ideal (𝓞 F) := fun ℓ => if h : ℓ ∈ Λ then c ⟨ℓ, h⟩ else ⊥
  have hω : ∀ ℓ ∈ Λ, (ω ℓ).IsMaximal ∧ (ℓ : 𝓞 F) ∈ ω ℓ := by
    intro ℓ hℓ
    simp only [ω, dite_eq_left_of_eq_true (eq_true hℓ)]
    exact (hSl ℓ hℓ _).1 (hcmem ⟨ℓ, hℓ⟩)
  have hT' : ∀ i ∈ T.filter (fun i => c ∈ E i), ∀ ℓ ∈ Λ, β i ∉ ω ℓ := by
    intro i hi ℓ hℓ
    have := (Finset.mem_filter.1 ((Fintype.mem_piFinset.1 (Finset.mem_filter.1 hi).2)
      ⟨ℓ, hℓ⟩)).2
    simpa [ω, dite_eq_left_of_eq_true (eq_true hℓ)] using this
  refine ⟨ω, hω, T.filter (fun i => c ∈ E i), Finset.filter_subset _ _, hc, hT', ?_⟩
  intro S hS S' hS' h
  refine prod_Q_eq_of_cross_eq Λ ω (fun ℓ hℓ => ⟨hΛp ℓ hℓ, hω ℓ hℓ⟩)
    (T.filter (fun i => c ∈ E i)) α β (fun i => ((Int.sign (Q i) : ℤ) : 𝓞 F))
    (fun i => (Q i).natAbs)
    (fun i hi => Int.natAbs_ne_zero.2 (hQ0 i (Finset.mem_filter.1 hi).1))
    (fun i hi => ?_) (fun i hi => ?_) hT' (fun i hi q hq hdvd => ?_) S S' hS hS' h
  · rcases (Q i).lt_or_gt_of_ne (hQ0 i (Finset.mem_filter.1 hi).1) with h1 | h1
    · rw [Int.sign_eq_neg_one_of_neg h1]; simp
    · rw [Int.sign_eq_one_of_pos h1]; simp
  · rw [hQ i (Finset.mem_filter.1 hi).1]
    have : ((Int.sign (Q i) * ((Q i).natAbs : ℤ) : ℤ) : 𝓞 F) = (Q i : 𝓞 F) := by
      rw [Int.sign_mul_natAbs]
    rw [← this, Int.cast_mul, Int.cast_natCast]
  · exact hΛ i (Finset.mem_filter.1 hi).1 q hq (Int.natCast_dvd.2 hdvd)

end AssemblagePlaces

/-! ## Comptage à `N` fixé -/

section ComptageN

/-- **Comptage à `N` fixé.** Si au plus `m` lignes de `T` partagent une même valeur de `Q`, le
nombre de parties de `k` lignes de produit `N ≠ 0` est au plus `(m · d(N))^k`. -/
theorem card_same_N_le {ι : Type*} [DecidableEq ι] (T : Finset ι) (Q : ι → ℕ) (m : ℕ)
    (hm : ∀ d, (T.filter (fun i => Q i = d)).card ≤ m) (k N : ℕ) (hN : N ≠ 0) :
    ((T.powersetCard k).filter (fun S => ∏ i ∈ S, Q i = N)).card ≤
      (m * N.divisors.card) ^ k := by
  classical
  set D := T.filter (fun i => Q i ∣ N)
  have hsub : (T.powersetCard k).filter (fun S => ∏ i ∈ S, Q i = N) ⊆ D.powersetCard k := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
    obtain ⟨hST, hSk⟩ := Finset.mem_powersetCard.1 hS1
    refine Finset.mem_powersetCard.2 ⟨fun i hi => Finset.mem_filter.2 ⟨hST hi, ?_⟩, hSk⟩
    rw [← hS2]; exact Finset.dvd_prod_of_mem _ hi
  have hD : D.card ≤ m * N.divisors.card := by
    have h1 : D.card = ∑ d ∈ N.divisors, (D.filter (fun i => Q i = d)).card :=
      Finset.card_eq_sum_card_fiberwise fun i hi =>
        Nat.mem_divisors.2 ⟨(Finset.mem_filter.1 hi).2, hN⟩
    rw [h1, mul_comm]
    refine (Finset.sum_le_sum fun d _ => ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (hm d)
  calc _ ≤ (D.powersetCard k).card := Finset.card_le_card hsub
    _ = D.card.choose k := Finset.card_powersetCard _ _
    _ ≤ D.card ^ k := Nat.choose_le_pow _ _
    _ ≤ _ := Nat.pow_le_pow_left hD _

open Classical in
/-- **Borne `r` aux places choisies.** Si, sur les lignes gardées `T'`, l'égalité croisée force
le même `N = ∏ |Q_i|` (conclusion de `exists_places_same_N`), si au plus `m` lignes de `T'`
partagent un même `|Q|` et si `d(N) ≤ δ` pour tout produit de `k` lignes, alors l'hypothèse
`hr` du squelette `choose_le_of_lines` vaut avec `r = (m δ)^k`. -/
theorem card_cross_le {ι R : Type*} [CommMonoid R] [DecidableEq ι] (T' : Finset ι)
    (α β : ι → R) (Q : ι → ℤ) (hQ0 : ∀ i ∈ T', Q i ≠ 0)
    (H : ∀ S ⊆ T', ∀ S' ⊆ T',
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i) →
        ∏ i ∈ S, (Q i).natAbs = ∏ i ∈ S', (Q i).natAbs)
    (m : ℕ) (hm : ∀ d, (T'.filter (fun i => (Q i).natAbs = d)).card ≤ m) (k δ : ℕ)
    (hδ : ∀ S ∈ T'.powersetCard k, (∏ i ∈ S, (Q i).natAbs).divisors.card ≤ δ) :
    ∀ S ∈ T'.powersetCard k, ((T'.powersetCard k).filter (fun S' =>
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i))).card ≤
        (m * δ) ^ k := by
  classical
  intro S hS
  have hSsub := (Finset.mem_powersetCard.1 hS).1
  set N := ∏ i ∈ S, (Q i).natAbs
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => Int.natAbs_ne_zero.2 (hQ0 i (hSsub hi))
  calc _ ≤ ((T'.powersetCard k).filter (fun S' => ∏ i ∈ S', (Q i).natAbs = N)).card := by
        refine Finset.card_le_card fun S' hS' => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS'
        exact Finset.mem_filter.2 ⟨h1, (H S hSsub S' (Finset.mem_powersetCard.1 h1).1 h2).symm⟩
    _ ≤ (m * N.divisors.card) ^ k := card_same_N_le T' _ m hm k N hN
    _ ≤ (m * δ) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hδ S hS)) _

end ComptageN

/-! ## Même `Q`, mêmes places ⇒ même idéal `(α)` -/

section MemeIdeal

variable {F : Type*} [Field F] [NumberField F]

/-- Un idéal maximal contenant le premier `ℓ` a une norme `≥ ℓ`. -/
theorem le_absNorm_of_mem {ℓ : ℕ} (hℓ : ℓ.Prime) (𝔩 : Ideal (𝓞 F)) [h𝔩 : 𝔩.IsMaximal]
    (hm : (ℓ : 𝓞 F) ∈ 𝔩) : ℓ ≤ Ideal.absNorm 𝔩 := by
  have h1 : Ideal.absNorm 𝔩 ∣ ℓ ^ Module.finrank ℤ (𝓞 F) := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hm)
    rw [Ideal.absNorm_span_singleton] at this
    have h2 : Algebra.norm ℤ ((ℓ : ℤ) : 𝓞 F) = (ℓ : ℤ) ^ Module.finrank ℤ (𝓞 F) := by
      rw [← Algebra.norm_algebraMap (S := 𝓞 F)]; rfl
    push_cast at h2
    rwa [h2, Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 h1
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hj
    exact h𝔩.ne_top hj
  rw [hj]
  exact Nat.le_self_pow hj0 ℓ

/-- **Une ligne gardée a un idéal `(α)` imposé.** `ω ℓ` : un idéal maximal au-dessus de chaque
premier `ℓ ∈ Λ` ; `Q ≠ 0` a tous ses facteurs premiers dans `Λ` ; `α β = Q`, `β ∉ ω ℓ` pour
`ℓ ∈ Λ` et `|N(α)| = Q` (vrai dans un corps quadratique, où `β` est le conjugué de `α`). Alors
`(α) = ∏_{ℓ ∈ Λ} (ω ℓ)^(v_ℓ(Q))` : l'idéal ne dépend que de `Q` et des places choisies. -/
theorem span_eq_prod_places (Λ : Finset ℕ) (ω : ℕ → Ideal (𝓞 F))
    (hω : ∀ ℓ ∈ Λ, ℓ.Prime ∧ (ω ℓ).IsMaximal ∧ (ℓ : 𝓞 F) ∈ ω ℓ)
    (Q : ℕ) (hQ0 : Q ≠ 0) (hΛ : ∀ q, q.Prime → q ∣ Q → q ∈ Λ)
    (α β : 𝓞 F) (hαβ : α * β = (Q : 𝓞 F)) (hβ : ∀ ℓ ∈ Λ, β ∉ ω ℓ)
    (hN : (Algebra.norm ℤ α).natAbs = Q) :
    Ideal.span {α} = ∏ ℓ ∈ Λ, ω ℓ ^ Q.factorization ℓ := by
  classical
  set J := ∏ ℓ ∈ Λ, ω ℓ ^ Q.factorization ℓ
  -- `J ∣ (α)`
  have hdvd : J ∣ Ideal.span {α} := by
    refine Finset.prod_dvd_of_coprime ?_ fun ℓ hℓ => ?_
    · intro ℓ hℓ ℓ' hℓ' hne
      obtain ⟨hp, hmax, hm⟩ := hω ℓ hℓ
      obtain ⟨hp', hmax', hm'⟩ := hω ℓ' hℓ'
      have hne' : ω ℓ ≠ ω ℓ' := by
        intro heq
        rw [← heq] at hm'
        have hcop : Nat.Coprime ℓ ℓ' := (Nat.coprime_primes hp hp').2 hne
        exact natCast_notMem_of_coprime (ω ℓ) hmax.ne_top hm (Nat.Coprime.symm hcop |>.symm |>
          fun h => by simpa [Nat.coprime_comm] using h) hm'
      exact (Ideal.isCoprime_of_isMaximal hne').pow
    · obtain ⟨hp, hmax, hm⟩ := hω ℓ hℓ
      have hbot : ω ℓ ≠ ⊥ := by
        intro hb; rw [hb] at hm
        exact (by exact_mod_cast hp.ne_zero : (ℓ : 𝓞 F) ≠ 0) ((Submodule.mem_bot _).1 hm)
      let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨ω ℓ, hmax.isPrime, hbot⟩
      show v.asIdeal ^ _ ∣ _
      rw [← v.intValuation_le_pow_iff_dvd]
      have h1 : v.intValuation α = v.intValuation (Q : 𝓞 F) := by
        have := intValuation_eq_of_notMem v (Q : ℤ) α β (by exact_mod_cast hαβ) (hβ ℓ hℓ)
        simpa using this
      rw [h1, intValuation_natCast_eq_pow v hp hm hQ0]
      have h2 : v.intValuation (ℓ : 𝓞 F) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
        (v.intValuation_le_pow_iff_mem _ 1).2 (by rw [pow_one]; exact hm)
      calc v.intValuation (ℓ : 𝓞 F) ^ Q.factorization ℓ
          ≤ WithZero.exp (-((1 : ℕ) : ℤ)) ^ Q.factorization ℓ := pow_le_pow_left₀ zero_le h2 _
        _ = WithZero.exp (-((Q.factorization ℓ : ℕ) : ℤ)) := by
          rw [← WithZero.exp_nsmul]; congr 1; push_cast; ring
  obtain ⟨K, hK⟩ := hdvd
  -- normes
  have hJ : Q ≤ Ideal.absNorm J := by
    have hQprod : Q = ∏ ℓ ∈ Λ, ℓ ^ Q.factorization ℓ := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hQ0]
      refine Finsupp.prod_of_support_subset _ (fun q hq => ?_) _ (fun _ _ => pow_zero _)
      exact hΛ q (Nat.prime_of_mem_primeFactors (Nat.support_factorization Q ▸ hq))
        (Nat.dvd_of_mem_primeFactors (Nat.support_factorization Q ▸ hq))
    rw [hQprod, map_prod]
    refine Finset.prod_le_prod fun ℓ hℓ => ?_
    rw [map_pow]
    obtain ⟨hp, hmax, hm⟩ := hω ℓ hℓ
    exact Nat.pow_le_pow_left (le_absNorm_of_mem hp (ω ℓ) hm) _
  have hspan : Ideal.absNorm (Ideal.span {α}) = Q := by rw [Ideal.absNorm_span_singleton, hN]
  rw [hK, map_mul] at hspan
  have hK1 : Ideal.absNorm K = 1 := by
    have hJ0 : 0 < Ideal.absNorm J := lt_of_lt_of_le (Nat.pos_of_ne_zero hQ0) hJ
    have hK0 : Ideal.absNorm K ≠ 0 := by
      intro h; rw [h, mul_zero] at hspan; exact hQ0 hspan.symm
    by_contra hne
    have : 2 ≤ Ideal.absNorm K := by omega
    have := Nat.mul_le_mul hJ this
    omega
  rw [hK, Ideal.absNorm_eq_one_iff.1 hK1, Ideal.mul_top]

/-- **Au plus 6 lignes gardées de même `Q`** dans un corps quadratique imaginaire : leurs `α` ont
tous l'idéal `∏ (ω ℓ)^(v_ℓ(Q))`, et un idéal principal a au plus 6 générateurs. -/
theorem ncard_kept_alpha_le_six (h2 : Module.finrank ℚ F = 2) (hreal : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (Λ : Finset ℕ) (ω : ℕ → Ideal (𝓞 F))
    (hω : ∀ ℓ ∈ Λ, ℓ.Prime ∧ (ω ℓ).IsMaximal ∧ (ℓ : 𝓞 F) ∈ ω ℓ)
    (Q : ℕ) (hQ0 : Q ≠ 0) (hΛ : ∀ q, q.Prime → q ∣ Q → q ∈ Λ) :
    {α : 𝓞 F | ∃ β : 𝓞 F, α * β = (Q : 𝓞 F) ∧ (∀ ℓ ∈ Λ, β ∉ ω ℓ) ∧
      (Algebra.norm ℤ α).natAbs = Q}.ncard ≤ 6 := by
  classical
  set I := ∏ ℓ ∈ Λ, ω ℓ ^ Q.factorization ℓ
  have hsub : {α : 𝓞 F | ∃ β : 𝓞 F, α * β = (Q : 𝓞 F) ∧ (∀ ℓ ∈ Λ, β ∉ ω ℓ) ∧
      (Algebra.norm ℤ α).natAbs = Q} ⊆ {x : 𝓞 F | Ideal.span {x} = I} := by
    rintro α ⟨β, hαβ, hβ, hN⟩
    exact span_eq_prod_places Λ ω hω Q hQ0 hΛ α β hαβ hβ hN
  have hfin : {x : 𝓞 F | Ideal.span {x} = I}.Finite := by
    have := finite_units_of_imag_quadratic h2 hreal
    rcases Set.eq_empty_or_nonempty {x : 𝓞 F | Ideal.span {x} = I} with he | ⟨x0, hx0⟩
    · rw [he]; exact Set.finite_empty
    refine Set.Finite.subset (Set.toFinite ((fun u : (𝓞 F)ˣ => x0 * (u : 𝓞 F)) '' Set.univ)) ?_
    intro x hx
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1
      ((show Ideal.span {x0} = I from hx0).trans (show Ideal.span {x} = I from hx).symm)
    exact ⟨u, Set.mem_univ _, hu⟩
  exact (Set.ncard_le_ncard hsub hfin).trans (ncard_generators_le_six h2 hreal I)

end MemeIdeal

/-! ## Norme d'une racine de ligne dans un corps quadratique -/

section NormeQuadratique

variable {F : Type*} [Field F] [NumberField F]

/-- Dans un corps quadratique galoisien, si `α + β = P`, `α β = Q` et `α ∉ ℚ`, alors
`N(α) = Q` : le groupe de Galois est `{1, σ}` avec `σ α = β`. -/
theorem norm_eq_of_quadratic [IsGalois ℚ F] (h2 : Module.finrank ℚ F = 2) (P Q : ℤ)
    (α β : 𝓞 F) (hP : α + β = (P : 𝓞 F)) (hQ : α * β = (Q : 𝓞 F))
    (hirr : (α : F) ∉ (algebraMap ℚ F).range) : Algebra.norm ℤ α = Q := by
  classical
  have hP' : (α : F) + β = algebraMap ℚ F P := by
    have h := congrArg (algebraMap (𝓞 F) F) hP
    rw [map_add, map_intCast] at h
    rw [map_intCast]; exact h
  have hQ' : (α : F) * β = algebraMap ℚ F Q := by
    have h := congrArg (algebraMap (𝓞 F) F) hQ
    rw [map_mul, map_intCast] at h
    rw [map_intCast]; exact h
  obtain ⟨σ, hσ⟩ := exists_algEquiv_swap (P : ℚ) (Q : ℚ) (α : F) (β : F) hP' hQ' hirr
  have hne : σ ≠ 1 := by
    intro h
    rw [h, AlgEquiv.one_apply] at hσ
    apply hirr
    refine ⟨(P : ℚ) / 2, ?_⟩
    rw [map_div₀, ← hP', ← hσ]
    simp only [map_ofNat]
    field_simp
    ring
  have hcard : Fintype.card (F ≃ₐ[ℚ] F) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, h2]
  have huniv : (Finset.univ : Finset (F ≃ₐ[ℚ] F)) = {1, σ} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, hcard, Finset.card_pair (Ne.symm hne)]
  have hnorm := Algebra.norm_eq_prod_automorphisms ℚ (α : F)
  rw [huniv, Finset.prod_pair (Ne.symm hne), AlgEquiv.one_apply, hσ, hQ'] at hnorm
  have h3 : (Algebra.norm ℚ (α : F)) = (Q : ℚ) := (algebraMap ℚ F).injective hnorm
  have h4 := Algebra.coe_norm_int (K := F) α
  rw [h3] at h4
  exact_mod_cast h4

end NormeQuadratique

/-! ## Le lemme des produits pour les lignes d'un même corps quadratique imaginaire -/

section CorpsFixe

variable {F : Type*} [Field F] [NumberField F]

/-- Dans un corps quadratique imaginaire, les générateurs d'un idéal forment un ensemble fini. -/
theorem finite_generators (h2 : Module.finrank ℚ F = 2)
    (hreal : NumberField.InfinitePlace.nrRealPlaces F = 0) (I : Ideal (𝓞 F)) :
    {x : 𝓞 F | Ideal.span {x} = I}.Finite := by
  have := finite_units_of_imag_quadratic h2 hreal
  rcases Set.eq_empty_or_nonempty {x : 𝓞 F | Ideal.span {x} = I} with he | ⟨x0, hx0⟩
  · rw [he]; exact Set.finite_empty
  refine Set.Finite.subset (Set.toFinite ((fun u : (𝓞 F)ˣ => x0 * (u : 𝓞 F)) '' Set.univ)) ?_
  intro x hx
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1
    ((show Ideal.span {x0} = I from hx0).trans (show Ideal.span {x} = I from hx).symm)
  exact ⟨u, Set.mem_univ _, hu⟩

/-- `(|Q| : ℤ) = sign Q · Q`. -/
theorem natAbs_eq_sign_mul (Q : ℤ) : ((Q.natAbs : ℕ) : ℤ) = Q.sign * Q := by
  rcases lt_trichotomy Q 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.natCast_natAbs, abs_of_neg h]; ring
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos h, Int.natCast_natAbs, abs_of_pos h]; ring

/-- **Le lemme des produits, lignes d'un même corps.** `F` quadratique imaginaire ; lignes de
Lucas `T` dans `𝓞 F` (`α + β = P`, `α β = Q`, `P, Q` premiers entre eux, `α ∉ ℚ`, `Q ≠ 0`),
deux lignes distinctes ayant des `α` distincts ; `p^K ∣ U_n(P, Q)` sur chaque ligne ; `β ∉ 𝔓`
avec `𝔓` au-dessus de `p` ; tailles `≤ c` ; `(2 c^(2k))^(4^k) < p^K` ; `Λ` contient les facteurs
premiers des `Q` ; `d(∏_S |Q_i|) ≤ δ` pour toute partie de `k` lignes. Alors une partie
`T' ⊆ T` de taille `≥ |T| / 2^w` (`w` : nombre maximal de facteurs premiers d'un `Q`) vérifie
`C(|T'|, k) ≤ (6 δ)^k · n`. -/
theorem choose_le_of_lucas_lines_field {ι : Type*} [IsGalois ℚ F] (h2 : Module.finrank ℚ F = 2)
    (hreal : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime) (hp𝔓 : (p : 𝓞 F) ∈ 𝔓)
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔓)
    (T : Finset ι) (k : ℕ) (P Q : ι → ℤ) (α β : ι → 𝓞 F)
    (hP : ∀ i ∈ T, α i + β i = (P i : 𝓞 F)) (hQ : ∀ i ∈ T, α i * β i = (Q i : 𝓞 F))
    (hPQ : ∀ i ∈ T, IsCoprime (P i) (Q i))
    (hirr : ∀ i ∈ T, ((α i : 𝓞 F) : F) ∉ (algebraMap ℚ F).range)
    (hQ0 : ∀ i ∈ T, Q i ≠ 0) (hinj : Set.InjOn α T)
    (hU : ∀ i ∈ T, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U (P i) (Q i) n)
    (hβ : ∀ i ∈ T, β i ∉ 𝔓)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ T, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (α i : F)‖ ≤ c)
    (hβ' : ∀ i ∈ T, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (β i : F)‖ ≤ c)
    (hlt : (2 * c ^ (2 * k)) ^ 4 ^ k < ((p ^ K : ℕ) : ℝ))
    (Λ : Finset ℕ) (hΛp : ∀ ℓ ∈ Λ, ℓ.Prime) (Sl : ℕ → Finset (Ideal (𝓞 F)))
    (hSl : ∀ ℓ ∈ Λ, ∀ 𝔩, 𝔩 ∈ Sl ℓ ↔ 𝔩.IsMaximal ∧ (ℓ : 𝓞 F) ∈ 𝔩)
    (hΛ : ∀ i ∈ T, ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q i → q ∈ Λ)
    (w : ℕ) (hw : ∀ i ∈ T, (Λ.filter (fun ℓ : ℕ => (ℓ : ℤ) ∣ Q i)).card ≤ w)
    (δ : ℕ) (hδ : ∀ S ∈ T.powersetCard k, (∏ i ∈ S, (Q i).natAbs).divisors.card ≤ δ) :
    ∃ T' ⊆ T, T.card ≤ 2 ^ w * T'.card ∧ T'.card.choose k ≤ (6 * δ) ^ k * n := by
  classical
  obtain ⟨ω, hω, T', hT'T, hcard, hkept, H⟩ :=
    exists_places_same_N Λ hΛp Sl hSl T P Q α β hPQ hP hQ hirr hQ0 hΛ w hw
  have hωp : ∀ ℓ ∈ Λ, ℓ.Prime ∧ (ω ℓ).IsMaximal ∧ (ℓ : 𝓞 F) ∈ ω ℓ :=
    fun ℓ hℓ => ⟨hΛp ℓ hℓ, hω ℓ hℓ⟩
  -- au plus 6 lignes gardées par valeur de `|Q|`
  have hm : ∀ d, (T'.filter (fun i => (Q i).natAbs = d)).card ≤ 6 := by
    intro d
    set A := T'.filter (fun i => (Q i).natAbs = d)
    rcases A.eq_empty_or_nonempty with hA | ⟨i0, hi0⟩
    · rw [hA, Finset.card_empty]; omega
    have hi0T : i0 ∈ T := hT'T (Finset.mem_filter.1 hi0).1
    have hd : (Q i0).natAbs = d := (Finset.mem_filter.1 hi0).2
    have hd0 : d ≠ 0 := hd ▸ Int.natAbs_ne_zero.2 (hQ0 i0 hi0T)
    have hΛd : ∀ q, q.Prime → q ∣ d → q ∈ Λ := fun q hq hqd =>
      hΛ i0 hi0T q hq (Int.natCast_dvd.2 (hd ▸ hqd))
    set J := ∏ ℓ ∈ Λ, ω ℓ ^ d.factorization ℓ
    have hsub : (↑(A.image α) : Set (𝓞 F)) ⊆ {x : 𝓞 F | Ideal.span {x} = J} := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨hiT', hid⟩ := Finset.mem_filter.1 hi
      have hiT := hT'T hiT'
      have hsign : ((Q i).sign : 𝓞 F) * (Q i).sign = 1 := by
        rcases (Q i).lt_or_gt_of_ne (hQ0 i hiT) with h1 | h1
        · rw [Int.sign_eq_neg_one_of_neg h1]; push_cast; ring
        · rw [Int.sign_eq_one_of_pos h1]; push_cast; ring
      refine span_eq_prod_places Λ ω hωp d hd0 hΛd (α i) ((Q i).sign * β i) ?_ ?_ ?_
      · rw [← hid, mul_left_comm, hQ i hiT, ← Int.cast_natCast (R := 𝓞 F), natAbs_eq_sign_mul,
          Int.cast_mul]
      · intro ℓ hℓ hmem
        apply hkept i hiT' ℓ hℓ
        have := Ideal.mul_mem_left (ω ℓ) ((Q i).sign : 𝓞 F) hmem
        rwa [← mul_assoc, hsign, one_mul] at this
      · rw [norm_eq_of_quadratic h2 (P i) (Q i) (α i) (β i) (hP i hiT) (hQ i hiT) (hirr i hiT), hid]
    have h6 := (Set.ncard_le_ncard hsub (finite_generators h2 hreal J)).trans
      (ncard_generators_le_six h2 hreal J)
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn
      (hinj.mono fun i hi => hT'T (Finset.mem_filter.1 hi).1)] at h6
    exact h6
  have hδ' : ∀ S ∈ T'.powersetCard k, (∏ i ∈ S, (Q i).natAbs).divisors.card ≤ δ := fun S hS =>
    hδ S (Finset.powersetCard_mono hT'T hS)
  have hr := card_cross_le T' α β Q (fun i hi => hQ0 i (hT'T hi)) H 6 hm k δ hδ'
  refine ⟨T', hT'T, hcard, ?_⟩
  exact choose_le_of_lucas_lines_any 𝔓 hp hp𝔓 hK hn T' k P Q α β
    (fun i hi => hP i (hT'T hi)) (fun i hi => hQ i (hT'T hi))
    (fun i hi => hU i (hT'T hi)) (fun _ => ⊤) (fun i _ => by
      rw [IntermediateField.finrank_top', h2])
    (fun i _ => IntermediateField.mem_top) (fun i _ => IntermediateField.mem_top)
    (fun i hi => hβ i (hT'T hi)) c hc (fun i hi => hα' i (hT'T hi))
    (fun i hi => hβ' i (hT'T hi)) hlt _ hr

/-- **Forme finale, lignes d'un même corps.** Sous les hypothèses de
`choose_le_of_lucas_lines_field`, il existe `M'` avec `|T| ≤ 2^w M'` et
`(M' + 1 − k)^k ≤ k! (6 δ)^k n` : `|T| ≤ 2^w (k − 1 + (k! (6δ)^k n)^(1/k))`. -/
theorem card_le_of_lucas_lines_field {ι : Type*} [IsGalois ℚ F] (h2 : Module.finrank ℚ F = 2)
    (hreal : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (𝔓 : Ideal (𝓞 F)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime) (hp𝔓 : (p : 𝓞 F) ∈ 𝔓)
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔓)
    (T : Finset ι) (k : ℕ) (P Q : ι → ℤ) (α β : ι → 𝓞 F)
    (hP : ∀ i ∈ T, α i + β i = (P i : 𝓞 F)) (hQ : ∀ i ∈ T, α i * β i = (Q i : 𝓞 F))
    (hPQ : ∀ i ∈ T, IsCoprime (P i) (Q i))
    (hirr : ∀ i ∈ T, ((α i : 𝓞 F) : F) ∉ (algebraMap ℚ F).range)
    (hQ0 : ∀ i ∈ T, Q i ≠ 0) (hinj : Set.InjOn α T)
    (hU : ∀ i ∈ T, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U (P i) (Q i) n)
    (hβ : ∀ i ∈ T, β i ∉ 𝔓)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ T, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (α i : F)‖ ≤ c)
    (hβ' : ∀ i ∈ T, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (β i : F)‖ ≤ c)
    (hlt : (2 * c ^ (2 * k)) ^ 4 ^ k < ((p ^ K : ℕ) : ℝ))
    (Λ : Finset ℕ) (hΛp : ∀ ℓ ∈ Λ, ℓ.Prime) (Sl : ℕ → Finset (Ideal (𝓞 F)))
    (hSl : ∀ ℓ ∈ Λ, ∀ 𝔩, 𝔩 ∈ Sl ℓ ↔ 𝔩.IsMaximal ∧ (ℓ : 𝓞 F) ∈ 𝔩)
    (hΛ : ∀ i ∈ T, ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q i → q ∈ Λ)
    (w : ℕ) (hw : ∀ i ∈ T, (Λ.filter (fun ℓ : ℕ => (ℓ : ℤ) ∣ Q i)).card ≤ w)
    (δ : ℕ) (hδ : ∀ S ∈ T.powersetCard k, (∏ i ∈ S, (Q i).natAbs).divisors.card ≤ δ) :
    ∃ M' : ℕ, T.card ≤ 2 ^ w * M' ∧
      (M' + 1 - k) ^ k ≤ k.factorial * ((6 * δ) ^ k * n) := by
  obtain ⟨T', -, hcard, hch⟩ := choose_le_of_lucas_lines_field h2 hreal 𝔓 hp hp𝔓 hK hn T k P Q
    α β hP hQ hPQ hirr hQ0 hinj hU hβ c hc hα' hβ' hlt Λ hΛp Sl hSl hΛ w hw δ hδ
  exact ⟨T'.card, hcard, pow_le_of_choose_le _ _ _ hch⟩

end CorpsFixe

/-! ## Comptage par couple (corps, `Q`) -/

section ComptageCorps

/-- **Comptage à `N` fixé, par étiquettes.** Chaque ligne porte une étiquette `f i` (son corps).
Si au plus `m` lignes partagent un même couple (étiquette, `Q`), le nombre de parties de `k`
lignes de produit `N ≠ 0` dont toutes les étiquettes sont dans `Φ` est au plus
`(m · |Φ| · d(N))^k`. -/
theorem card_same_N_le_labels {ι φ : Type*} [DecidableEq ι] [DecidableEq φ] (T : Finset ι)
    (Q : ι → ℕ) (f : ι → φ) (m : ℕ)
    (hm : ∀ d a, (T.filter (fun i => Q i = d ∧ f i = a)).card ≤ m) (Φ : Finset φ) (k N : ℕ)
    (hN : N ≠ 0) :
    ((T.powersetCard k).filter (fun S => ∏ i ∈ S, Q i = N ∧ ∀ i ∈ S, f i ∈ Φ)).card ≤
      (m * Φ.card * N.divisors.card) ^ k := by
  classical
  set D := T.filter (fun i => Q i ∣ N ∧ f i ∈ Φ)
  have hsub : (T.powersetCard k).filter (fun S => ∏ i ∈ S, Q i = N ∧ ∀ i ∈ S, f i ∈ Φ) ⊆
      D.powersetCard k := by
    intro S hS
    obtain ⟨hS1, hS2, hS3⟩ := Finset.mem_filter.1 hS
    obtain ⟨hST, hSk⟩ := Finset.mem_powersetCard.1 hS1
    refine Finset.mem_powersetCard.2 ⟨fun i hi => Finset.mem_filter.2 ⟨hST hi, ?_, hS3 i hi⟩, hSk⟩
    rw [← hS2]; exact Finset.dvd_prod_of_mem _ hi
  have hD : D.card ≤ m * Φ.card * N.divisors.card := by
    have h1 : D.card = ∑ p ∈ N.divisors ×ˢ Φ, (D.filter (fun i => (Q i, f i) = p)).card :=
      Finset.card_eq_sum_card_fiberwise fun i hi => by
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
        exact Finset.mem_product.2 ⟨Nat.mem_divisors.2 ⟨h1, hN⟩, h2⟩
    rw [h1]
    calc ∑ p ∈ N.divisors ×ˢ Φ, (D.filter (fun i => (Q i, f i) = p)).card
        ≤ ∑ p ∈ N.divisors ×ˢ Φ, m := Finset.sum_le_sum fun p _ => by
          refine (Finset.card_le_card fun i hi => ?_).trans (hm p.1 p.2)
          obtain ⟨hiD, hip⟩ := Finset.mem_filter.1 hi
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hiD).1, by rw [← hip], by rw [← hip]⟩
      _ = m * Φ.card * N.divisors.card := by
          rw [Finset.sum_const, Finset.card_product, smul_eq_mul]; ring
  calc _ ≤ (D.powersetCard k).card := Finset.card_le_card hsub
    _ = D.card.choose k := Finset.card_powersetCard _ _
    _ ≤ D.card ^ k := Nat.choose_le_pow _ _
    _ ≤ _ := Nat.pow_le_pow_left hD _

open Classical in
/-- **Borne `r` pour des lignes dans des corps différents.** Sur les lignes gardées `T'` :
l'égalité croisée force le même `N` (`exists_places_same_N`) ; au plus `m` lignes partagent un
même couple (corps, `|Q|`) (`m = 6`, `ncard_kept_alpha_le_six`) ; et les corps des lignes d'une
partie `S'` en égalité croisée avec `S` sont pris dans un ensemble `Φ S` d'au plus `ρ` corps
(théorie de Galois : `ℚ(w)` détermine les corps). Alors `r = (m ρ δ)^k`. -/
theorem card_cross_le_labels {ι R φ : Type*} [CommMonoid R] [DecidableEq ι] [DecidableEq φ]
    (T' : Finset ι) (α β : ι → R) (Q : ι → ℤ) (f : ι → φ) (hQ0 : ∀ i ∈ T', Q i ≠ 0)
    (H : ∀ S ⊆ T', ∀ S' ⊆ T',
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i) →
        ∏ i ∈ S, (Q i).natAbs = ∏ i ∈ S', (Q i).natAbs)
    (m : ℕ) (hm : ∀ d a, (T'.filter (fun i => (Q i).natAbs = d ∧ f i = a)).card ≤ m)
    (k ρ δ : ℕ) (Φ : Finset ι → Finset φ) (hΦρ : ∀ S ∈ T'.powersetCard k, (Φ S).card ≤ ρ)
    (hΦ : ∀ S ∈ T'.powersetCard k, ∀ S' ∈ T'.powersetCard k,
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i) →
        ∀ j ∈ S', f j ∈ Φ S)
    (hδ : ∀ S ∈ T'.powersetCard k, (∏ i ∈ S, (Q i).natAbs).divisors.card ≤ δ) :
    ∀ S ∈ T'.powersetCard k, ((T'.powersetCard k).filter (fun S' =>
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i))).card ≤
        (m * ρ * δ) ^ k := by
  intro S hS
  have hSsub := (Finset.mem_powersetCard.1 hS).1
  set N := ∏ i ∈ S, (Q i).natAbs
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => Int.natAbs_ne_zero.2 (hQ0 i (hSsub hi))
  calc _ ≤ ((T'.powersetCard k).filter (fun S' =>
        ∏ i ∈ S', (Q i).natAbs = N ∧ ∀ i ∈ S', f i ∈ Φ S)).card := by
        refine Finset.card_le_card fun S' hS' => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS'
        exact Finset.mem_filter.2 ⟨h1, (H S hSsub S' (Finset.mem_powersetCard.1 h1).1 h2).symm,
          hΦ S hS S' h1 h2⟩
    _ ≤ (m * (Φ S).card * N.divisors.card) ^ k :=
        card_same_N_le_labels T' _ f m hm (Φ S) k N hN
    _ ≤ (m * ρ * δ) ^ k :=
        Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hΦρ S hS)) (hδ S hS)) _

end ComptageCorps

/-! ## Restriction des places de `L` à un sous-corps quadratique `E` -/

section Restriction

/-- Un corps quadratique sur `ℚ` est galoisien. -/
theorem isGalois_of_finrank_two {E : Type*} [Field E] [NumberField E]
    (h2 : Module.finrank ℚ E = 2) : IsGalois ℚ E := by
  haveI : Algebra.IsQuadraticExtension ℚ E := { finrank_eq_two' := h2 }
  infer_instance

variable {L : Type*} [Field L] [NumberField L]

/-- L'élément de `𝓞 E` défini par un entier de `L` qui tombe dans `E`. -/
def toSub (E : IntermediateField ℚ L) (x : 𝓞 L) (hx : (x : L) ∈ E) : 𝓞 E :=
  ⟨⟨(x : L), hx⟩, (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ E L)
    Subtype.val_injective).1 (NumberField.RingOfIntegers.isIntegral_coe x)⟩

theorem mapRingHom_toSub (E : IntermediateField ℚ L) (x : 𝓞 L) (hx : (x : L) ∈ E) :
    NumberField.RingOfIntegers.mapRingHom (algebraMap E L) (toSub E x hx) = x := by
  ext; rfl

/-- **Au plus 6 lignes gardées par couple (corps, `|Q|`).** `E ⊆ L` quadratique imaginaire ;
les lignes de `A` ont `α, β ∈ E`, `|Q| = d`, sont gardées aux places `ω ℓ` de `L`, et deux
lignes distinctes ont des `α` distincts. Alors `|A| ≤ 6`. On restreint les places à `E`
(`ω ℓ ∩ 𝓞 E` est maximal, contient `ℓ`, évite `β`) et on applique `span_eq_prod_places`. -/
theorem card_kept_same_field_le_six (E : IntermediateField ℚ L) (h2 : Module.finrank ℚ E = 2)
    (hreal : NumberField.InfinitePlace.nrRealPlaces E = 0)
    (Λ : Finset ℕ) (ω : ℕ → Ideal (𝓞 L))
    (hω : ∀ ℓ ∈ Λ, ℓ.Prime ∧ (ω ℓ).IsMaximal ∧ (ℓ : 𝓞 L) ∈ ω ℓ)
    {ι : Type*} (A : Finset ι) (P Q : ι → ℤ) (α β : ι → 𝓞 L) (d : ℕ)
    (hP : ∀ i ∈ A, α i + β i = (P i : 𝓞 L)) (hQ : ∀ i ∈ A, α i * β i = (Q i : 𝓞 L))
    (hirr : ∀ i ∈ A, ((α i : 𝓞 L) : L) ∉ (algebraMap ℚ L).range)
    (hd : ∀ i ∈ A, (Q i).natAbs = d) (hd0 : d ≠ 0)
    (hΛ : ∀ q, q.Prime → q ∣ d → q ∈ Λ)
    (hαE : ∀ i ∈ A, (α i : L) ∈ E) (hβE : ∀ i ∈ A, (β i : L) ∈ E)
    (hkept : ∀ i ∈ A, ∀ ℓ ∈ Λ, β i ∉ ω ℓ) (hinj : Set.InjOn α A) :
    A.card ≤ 6 := by
  classical
  haveI := isGalois_of_finrank_two (E := E) h2
  set φ := NumberField.RingOfIntegers.mapRingHom (algebraMap E L)
  have hφinj : Function.Injective φ := by
    intro x y hxy
    ext
    have := congrArg (fun z : 𝓞 L => (z : L)) hxy
    simpa [φ] using this
  let ωE : ℕ → Ideal (𝓞 E) := fun ℓ => (ω ℓ).comap φ
  have hωE : ∀ ℓ ∈ Λ, ℓ.Prime ∧ (ωE ℓ).IsMaximal ∧ (ℓ : 𝓞 E) ∈ ωE ℓ := by
    intro ℓ hℓ
    obtain ⟨hp, hmax, hm⟩ := hω ℓ hℓ
    have hmE : (ℓ : 𝓞 E) ∈ ωE ℓ := by
      show φ (ℓ : 𝓞 E) ∈ ω ℓ
      rw [map_natCast]; exact hm
    refine ⟨hp, Ideal.IsPrime.isMaximal (Ideal.comap_isPrime (ω ℓ) φ) ?_, hmE⟩
    intro hb
    rw [hb] at hmE
    exact (by exact_mod_cast hp.ne_zero : (ℓ : 𝓞 E) ≠ 0) ((Submodule.mem_bot _).1 hmE)
  set I := ∏ ℓ ∈ Λ, ωE ℓ ^ d.factorization ℓ
  let g : ι → 𝓞 E := fun i => if h : i ∈ A then toSub E (α i) (hαE i h) else 0
  have hg : ∀ i ∈ A, φ (g i) = α i := by
    intro i hi; simp only [g, dite_eq_left_of_eq_true (eq_true hi)]; exact mapRingHom_toSub E _ _
  have hsub : (↑(A.image g) : Set (𝓞 E)) ⊆ {x : 𝓞 E | Ideal.span {x} = I} := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    set aE := g i
    set bE := toSub E (β i) (hβE i hi)
    have hbE : φ bE = β i := mapRingHom_toSub E _ _
    have hQE : aE * bE = (Q i : 𝓞 E) := hφinj (by rw [map_mul, hg i hi, hbE, map_intCast, hQ i hi])
    have hPE : aE + bE = (P i : 𝓞 E) := hφinj (by rw [map_add, hg i hi, hbE, map_intCast, hP i hi])
    have hirrE : ((aE : 𝓞 E) : E) ∉ (algebraMap ℚ E).range := by
      rintro ⟨q, hq⟩
      apply hirr i hi
      refine ⟨q, ?_⟩
      have h1 := congrArg (algebraMap E L) hq
      rw [← IsScalarTower.algebraMap_apply] at h1
      rw [h1, ← hg i hi]; rfl
    have hsign : ((Q i).sign : 𝓞 E) * (Q i).sign = 1 := by
      have hQ0 : Q i ≠ 0 := fun h => hd0 (by rw [← hd i hi, h]; rfl)
      rcases (Q i).lt_or_gt_of_ne hQ0 with h1 | h1
      · rw [Int.sign_eq_neg_one_of_neg h1]; push_cast; ring
      · rw [Int.sign_eq_one_of_pos h1]; push_cast; ring
    refine span_eq_prod_places Λ ωE hωE d hd0 hΛ aE ((Q i).sign * bE) ?_ ?_ ?_
    · rw [← hd i hi, mul_left_comm, hQE, ← Int.cast_natCast (R := 𝓞 E), natAbs_eq_sign_mul,
        Int.cast_mul]
    · intro ℓ hℓ hmem
      apply hkept i hi ℓ hℓ
      have h1 := Ideal.mul_mem_left (ωE ℓ) ((Q i).sign : 𝓞 E) hmem
      rw [← mul_assoc, hsign, one_mul] at h1
      rw [← hbE]; exact h1
    · rw [norm_eq_of_quadratic h2 (P i) (Q i) aE bE hPE hQE hirrE, hd i hi]
  have h6 := (Set.ncard_le_ncard hsub (finite_generators h2 hreal I)).trans
    (ncard_generators_le_six h2 hreal I)
  have hginj : Set.InjOn g A := by
    intro i hi j hj hij
    apply hinj hi hj
    rw [← hg i hi, ← hg j hj, hij]
  rwa [Set.ncard_coe_finset, Finset.card_image_of_injOn hginj] at h6

end Restriction

/-! ## Galois : un automorphisme qui fixe `w` fixe chaque `α` -/

section GaloisFixe

variable {L : Type*} [Field L] [NumberField L]

/-- La valuation en `v`, vue sur `Lˣ` à valeurs dans `ℤ` multiplicatif, et inversée (positive
sur les entiers). -/
noncomputable def vU (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) : Lˣ →* Multiplicative ℤ :=
  invMonoidHom.comp (WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (v.valuation L).toMonoidWithZeroHom.toMonoidHom))

theorem coe_vU_inv (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (u : Lˣ) :
    (((vU v u)⁻¹ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = v.valuation L (u : L) := by
  simp only [vU, MonoidHom.coe_comp, Function.comp_apply, invMonoidHom_apply, inv_inv,
    MulEquiv.coe_toMonoidHom]
  rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]
  rfl

theorem one_le_vU_iff (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (u : Lˣ) :
    1 ≤ vU v u ↔ v.valuation L (u : L) ≤ 1 := by
  rw [← coe_vU_inv, ← WithZero.coe_one, WithZero.coe_le_coe, inv_le_one']

theorem one_lt_vU_iff (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (u : Lˣ) :
    1 < vU v u ↔ v.valuation L (u : L) < 1 := by
  rw [← coe_vU_inv, ← WithZero.coe_one, WithZero.coe_lt_coe, inv_lt_one']

/-- Un automorphisme envoie une racine de `X² − P X + Q` sur l'une des deux racines. -/
theorem algEquiv_root_eq (σ : L ≃ₐ[ℚ] L) (a b : L) (P Q : ℤ) (hP : a + b = P) (hQ : a * b = Q) :
    σ a = a ∨ σ a = b := by
  have hP' : σ a + σ b = P := by rw [← map_add, hP, map_intCast]
  have hQ' : σ a * σ b = Q := by rw [← map_mul, hQ, map_intCast]
  have h : (σ a - a) * (σ a - b) = 0 := by linear_combination σ a * hP' - hQ' - σ a * hP + hQ
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- **Un automorphisme qui fixe `w = ∏_S α_j/β_j` fixe chaque `α_j`.** Lignes gardées aux places
`ω ℓ` (`β_j ∉ ω ℓ`), chaque `Q_j` ayant un facteur premier dans `Λ`. Sinon `σ` inverserait
certains facteurs `γ_j = α_j/β_j`, ce que les valuations aux places choisies interdisent. -/
theorem fix_alpha_of_fix_prod {ι : Type*} [DecidableEq ι] (σ : L ≃ₐ[ℚ] L) (S : Finset ι)
    (P Q : ι → ℤ) (α β : ι → 𝓞 L)
    (hP : ∀ j ∈ S, α j + β j = (P j : 𝓞 L)) (hQ : ∀ j ∈ S, α j * β j = (Q j : 𝓞 L))
    (hQ0 : ∀ j ∈ S, Q j ≠ 0) (Λ : Finset ℕ) (ω : ℕ → Ideal (𝓞 L))
    (hω : ∀ ℓ ∈ Λ, ℓ.Prime ∧ (ω ℓ).IsMaximal ∧ (ℓ : 𝓞 L) ∈ ω ℓ)
    (hkept : ∀ j ∈ S, ∀ ℓ ∈ Λ, β j ∉ ω ℓ) (hfac : ∀ j ∈ S, ∃ ℓ ∈ Λ, (ℓ : ℤ) ∣ Q j)
    (hσ : σ (∏ j ∈ S, (α j : L) / β j) = ∏ j ∈ S, (α j : L) / β j) :
    ∀ j ∈ S, σ (α j : L) = α j := by
  classical
  have hPL : ∀ j ∈ S, (α j : L) + β j = P j := fun j hj => by
    have := congrArg (algebraMap (𝓞 L) L) (hP j hj); simpa using this
  have hQL : ∀ j ∈ S, (α j : L) * β j = Q j := fun j hj => by
    have := congrArg (algebraMap (𝓞 L) L) (hQ j hj); simpa using this
  have hab0 : ∀ j ∈ S, (α j : L) ≠ 0 ∧ (β j : L) ≠ 0 := by
    intro j hj
    have h := hQL j hj
    have hq : (Q j : L) ≠ 0 := by exact_mod_cast hQ0 j hj
    exact ⟨fun h0 => hq (by rw [← h, h0, zero_mul]), fun h0 => hq (by rw [← h, h0, mul_zero])⟩
  let γ : ι → Lˣ := fun j =>
    if h : j ∈ S then Units.mk0 ((α j : L) / β j) (div_ne_zero (hab0 j h).1 (hab0 j h).2) else 1
  have hγ : ∀ j ∈ S, (γ j : L) = (α j : L) / β j := fun j hj => by
    simp only [γ, dite_eq_left_of_eq_true (eq_true hj), Units.val_mk0]
  set T := S.filter (fun j => σ (α j : L) ≠ α j)
  -- action de `σ` sur `γ_j`
  have hσγ : ∀ j ∈ S, σ (γ j : L) = ((if j ∈ T then (γ j)⁻¹ else γ j : Lˣ) : L) := by
    intro j hj
    have hb : σ (β j : L) = (P j : L) - σ (α j) := by
      rw [eq_sub_iff_add_eq, add_comm, ← map_add, hPL j hj, map_intCast]
    rw [hγ j hj, map_div₀]
    by_cases hjT : j ∈ T
    · rw [if_pos hjT, Units.val_inv_eq_inv_val, hγ j hj, inv_div]
      have hne := (Finset.mem_filter.1 hjT).2
      have hσa : σ (α j : L) = β j :=
        (algEquiv_root_eq σ _ _ (P j) (Q j) (hPL j hj) (hQL j hj)).resolve_left hne
      rw [hb, hσa, ← hPL j hj]; ring_nf
    · rw [if_neg hjT, hγ j hj]
      have hσa : σ (α j : L) = α j := by
        by_contra hne; exact hjT (Finset.mem_filter.2 ⟨hj, hne⟩)
      rw [hb, hσa, ← hPL j hj]; ring_nf
  have hprod : ∏ j ∈ S, (if j ∈ T then (γ j)⁻¹ else γ j) = ∏ j ∈ S, γ j := by
    ext
    rw [Units.coe_prod, Units.coe_prod]
    rw [← Finset.prod_congr rfl hσγ, ← map_prod, Finset.prod_congr rfl hγ, hσ]
  -- places
  let pl : Λ → IsDedekindDomain.HeightOneSpectrum (𝓞 L) := fun ℓ =>
    ⟨ω ℓ, (hω ℓ ℓ.2).2.1.isPrime, by
      intro hb
      have hm := (hω ℓ ℓ.2).2.2
      rw [hb] at hm
      exact (by exact_mod_cast (hω ℓ ℓ.2).1.ne_zero : ((ℓ : ℕ) : 𝓞 L) ≠ 0)
        ((Submodule.mem_bot _).1 hm)⟩
  have hval : ∀ l : Λ, ∀ j ∈ S, (pl l).valuation L (γ j : L) = (pl l).intValuation (α j) := by
    intro l j hj
    rw [hγ j hj, map_div₀]
    have h1 : (pl l).valuation L (β j : L) = 1 := by
      rw [show (β j : L) = algebraMap (𝓞 L) L (β j) from rfl, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact ((pl l).intValuation_eq_one_iff_mem_primeCompl _).2 (hkept j hj l l.2)
    rw [h1, div_one, show (α j : L) = algebraMap (𝓞 L) L (α j) from rfl,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hT := inverted_set_empty (fun l => vU (pl l)) γ S T
    (fun l j hj => by
      rw [one_le_vU_iff, hval l j hj]; exact (pl l).intValuation_le_one _)
    (fun j hj => by
      obtain ⟨ℓ, hℓ, hdvd⟩ := hfac j hj
      refine ⟨⟨ℓ, hℓ⟩, ?_⟩
      rw [one_lt_vU_iff, hval _ j hj, (pl _).intValuation_lt_one_iff_mem]
      show α j ∈ ω ℓ
      have hQω : ((Q j : ℤ) : 𝓞 L) ∈ ω ℓ := by
        obtain ⟨c, hc⟩ := hdvd
        rw [hc]; push_cast
        exact Ideal.mul_mem_right _ _ (hω ℓ hℓ).2.2
      rw [← hQ j hj] at hQω
      exact ((hω ℓ hℓ).2.1.isPrime.mem_or_mem hQω).resolve_right (hkept j hj ℓ hℓ))
    (Finset.filter_subset _ _) hprod
  intro j hj
  by_contra hne
  have : j ∈ T := Finset.mem_filter.2 ⟨hj, hne⟩
  rw [hT] at this
  exact Finset.notMem_empty _ this

/-- **Les corps des lignes sont dans `ℚ(w)`.** `L` galoisien ; pour des lignes gardées `S, S'`
en égalité croisée, chaque `α_j` (`j ∈ S'`) est dans `ℚ(w)`, `w = ∏_S α_i/β_i` : tout
automorphisme qui fixe `w` fixe `α_j` (`fix_alpha_of_fix_prod`), et `ℚ(w)` est le corps fixe de
son groupe de Galois. -/
theorem adjoin_le_of_cross {ι : Type*} [DecidableEq ι] [IsGalois ℚ L] (S S' : Finset ι)
    (P Q : ι → ℤ) (α β : ι → 𝓞 L)
    (hP : ∀ j ∈ S', α j + β j = (P j : 𝓞 L)) (hQ : ∀ j ∈ S ∪ S', α j * β j = (Q j : 𝓞 L))
    (hQ0 : ∀ j ∈ S ∪ S', Q j ≠ 0) (Λ : Finset ℕ) (ω : ℕ → Ideal (𝓞 L))
    (hω : ∀ ℓ ∈ Λ, ℓ.Prime ∧ (ω ℓ).IsMaximal ∧ (ℓ : 𝓞 L) ∈ ω ℓ)
    (hkept : ∀ j ∈ S', ∀ ℓ ∈ Λ, β j ∉ ω ℓ) (hfac : ∀ j ∈ S', ∃ ℓ ∈ Λ, (ℓ : ℤ) ∣ Q j)
    (h : (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i)) :
    ∀ j ∈ S', IntermediateField.adjoin ℚ {(α j : L)} ≤
      IntermediateField.adjoin ℚ {∏ i ∈ S, (α i : L) / β i} := by
  classical
  have hβ0 : ∀ j ∈ S ∪ S', (β j : L) ≠ 0 := by
    intro j hj h0
    have := congrArg (algebraMap (𝓞 L) L) (hQ j hj)
    simp only [map_mul, map_intCast] at this
    exact (by exact_mod_cast hQ0 j hj : (Q j : L) ≠ 0) (by rw [← this]; simp [h0])
  -- `w_S = w_{S'}`
  have hw : ∏ i ∈ S, (α i : L) / β i = ∏ i ∈ S', (α i : L) / β i := by
    have h' := congrArg (algebraMap (𝓞 L) L) h
    simp only [map_mul, map_prod] at h'
    have hS0 : ∏ i ∈ S, (β i : L) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => hβ0 i (Finset.mem_union_left _ hi)
    have hS'0 : ∏ i ∈ S', (β i : L) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => hβ0 i (Finset.mem_union_right _ hi)
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_eq_div_iff hS0 hS'0]
    exact h'
  intro j hj
  rw [IntermediateField.adjoin_simple_le_iff, ← IsGalois.fixedField_fixingSubgroup
    (IntermediateField.adjoin ℚ {∏ i ∈ S, (α i : L) / β i})]
  rintro ⟨σ, hσ⟩
  have hσw : σ (∏ i ∈ S', (α i : L) / β i) = ∏ i ∈ S', (α i : L) / β i := by
    rw [← hw]
    exact (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ _
      (IntermediateField.mem_adjoin_simple_self ℚ _)
  exact fix_alpha_of_fix_prod σ S' P Q α β hP (fun i hi => hQ i (Finset.mem_union_right _ hi))
    (fun i hi => hQ0 i (Finset.mem_union_right _ hi)) Λ ω hω hkept hfac hσw j hj

end GaloisFixe

/-! ## Le lemme des produits, lignes dans des corps quadratiques différents -/

section General

variable {L : Type*} [Field L] [NumberField L]

/-- `ℚ(α)` est de degré `2` si `α` est racine irrationnelle de `X² − P X + Q`. -/
theorem finrank_adjoin_eq_two (P Q : ℤ) (a b : L) (hP : a + b = P) (hQ : a * b = Q)
    (hirr : a ∉ (algebraMap ℚ L).range) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {a}) = 2 := by
  classical
  open Polynomial in
  let f : ℚ[X] := X ^ 2 - C (P : ℚ) * X + C (Q : ℚ)
  have hfmon : f.Monic := by simp only [f]; monicity!
  have hfdeg : f.natDegree = 2 := by simp only [f]; compute_degree!
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hroot : Polynomial.aeval a f = 0 := by
    simp only [f, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      map_intCast]
    linear_combination a * hP - hQ
  have hdvd : minpoly ℚ a ∣ f := minpoly.dvd ℚ a hroot
  have h2 : 2 ≤ (minpoly ℚ a).natDegree := (minpoly.two_le_natDegree_iff hint).2 hirr
  have hle : (minpoly ℚ a).natDegree ≤ 2 :=
    hfdeg ▸ Polynomial.natDegree_le_of_dvd hdvd hfmon.ne_zero
  rw [IntermediateField.adjoin.finrank hint]
  omega

/-- **Le lemme des produits pour des lignes de corps quadratiques imaginaires différents.**
`L` galoisien contient toutes les lignes ; chaque `ℚ(α_i)` est imaginaire ; `|Q_i| > 1` ;
`ρ` majore le nombre de sous-corps quadratiques de `ℚ(w)` pour `w = ∏_S α/β` (hypothèse `hΦ`,
`hΦρ`). Alors une partie `T' ⊆ T` de taille `≥ |T| / 2^t` vérifie
`C(|T'|, k) ≤ (6 ρ δ)^k · n`. -/
theorem choose_le_of_lucas_lines_general {ι : Type*} [IsGalois ℚ L]
    (𝔓 : Ideal (𝓞 L)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime) (hp𝔓 : (p : 𝓞 L) ∈ 𝔓)
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 L) ∉ 𝔓)
    (T : Finset ι) (k : ℕ) (P Q : ι → ℤ) (α β : ι → 𝓞 L)
    (hP : ∀ i ∈ T, α i + β i = (P i : 𝓞 L)) (hQ : ∀ i ∈ T, α i * β i = (Q i : 𝓞 L))
    (hPQ : ∀ i ∈ T, IsCoprime (P i) (Q i))
    (hirr : ∀ i ∈ T, ((α i : 𝓞 L) : L) ∉ (algebraMap ℚ L).range)
    (himag : ∀ i ∈ T, NumberField.InfinitePlace.nrRealPlaces
      (IntermediateField.adjoin ℚ {(α i : L)}) = 0)
    (hQ0 : ∀ i ∈ T, Q i ≠ 0) (hQ1 : ∀ i ∈ T, (Q i).natAbs ≠ 1) (hinj : Set.InjOn α T)
    (hU : ∀ i ∈ T, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U (P i) (Q i) n)
    (hβ : ∀ i ∈ T, β i ∉ 𝔓)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ T, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (α i : L)‖ ≤ c)
    (hβ' : ∀ i ∈ T, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (β i : L)‖ ≤ c)
    (hlt : (2 * c ^ (2 * k)) ^ 4 ^ k < ((p ^ K : ℕ) : ℝ))
    (Λ : Finset ℕ) (hΛp : ∀ ℓ ∈ Λ, ℓ.Prime) (Sl : ℕ → Finset (Ideal (𝓞 L)))
    (hSl : ∀ ℓ ∈ Λ, ∀ 𝔩, 𝔩 ∈ Sl ℓ ↔ 𝔩.IsMaximal ∧ (ℓ : 𝓞 L) ∈ 𝔩)
    (hΛ : ∀ i ∈ T, ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q i → q ∈ Λ)
    (t : ℕ) (ht : ∀ i ∈ T, (Λ.filter (fun ℓ : ℕ => (ℓ : ℤ) ∣ Q i)).card ≤ t)
    (ρ : ℕ) (Φ : Finset ι → Finset (IntermediateField ℚ L))
    (hΦ : ∀ S ⊆ T, ∀ E : IntermediateField ℚ L, Module.finrank ℚ E = 2 →
      E ≤ IntermediateField.adjoin ℚ {∏ i ∈ S, (α i : L) / β i} → E ∈ Φ S)
    (hΦρ : ∀ S ∈ T.powersetCard k, (Φ S).card ≤ ρ)
    (δ : ℕ) (hδ : ∀ S ∈ T.powersetCard k, (∏ i ∈ S, (Q i).natAbs).divisors.card ≤ δ) :
    ∃ T' ⊆ T, T.card ≤ 2 ^ t * T'.card ∧ T'.card.choose k ≤ (6 * ρ * δ) ^ k * n := by
  classical
  obtain ⟨ω, hω, T', hT'T, hcard, hkept, H⟩ :=
    exists_places_same_N Λ hΛp Sl hSl T P Q α β hPQ hP hQ hirr hQ0 hΛ t ht
  have hωp : ∀ ℓ ∈ Λ, ℓ.Prime ∧ (ω ℓ).IsMaximal ∧ (ℓ : 𝓞 L) ∈ ω ℓ :=
    fun ℓ hℓ => ⟨hΛp ℓ hℓ, hω ℓ hℓ⟩
  let f : ι → IntermediateField ℚ L := fun i => IntermediateField.adjoin ℚ {(α i : L)}
  have hPL : ∀ i ∈ T, (α i : L) + β i = P i := fun i hi => by
    have := congrArg (algebraMap (𝓞 L) L) (hP i hi); simpa using this
  have hQL : ∀ i ∈ T, (α i : L) * β i = Q i := fun i hi => by
    have := congrArg (algebraMap (𝓞 L) L) (hQ i hi); simpa using this
  have hf2 : ∀ i ∈ T, Module.finrank ℚ (f i) = 2 := fun i hi =>
    finrank_adjoin_eq_two (P i) (Q i) _ _ (hPL i hi) (hQL i hi) (hirr i hi)
  have hαf : ∀ i, (α i : L) ∈ f i := fun i => IntermediateField.mem_adjoin_simple_self ℚ _
  have hβf : ∀ i ∈ T, (β i : L) ∈ f i := fun i hi => by
    have : (β i : L) = P i - α i := by rw [← hPL i hi]; ring
    rw [this]
    exact (f i).sub_mem (by simpa using (f i).intCast_mem (P i)) (hαf i)
  have hfac : ∀ i ∈ T, ∃ ℓ ∈ Λ, (ℓ : ℤ) ∣ Q i := by
    intro i hi
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (hQ1 i hi)
    exact ⟨q, hΛ i hi q hq (Int.natCast_dvd.2 hqd), Int.natCast_dvd.2 hqd⟩
  -- au plus 6 lignes gardées par couple (corps, |Q|)
  have hm : ∀ d E, (T'.filter (fun i => (Q i).natAbs = d ∧ f i = E)).card ≤ 6 := by
    intro d E
    set A := T'.filter (fun i => (Q i).natAbs = d ∧ f i = E)
    rcases A.eq_empty_or_nonempty with hA | ⟨i0, hi0⟩
    · rw [hA, Finset.card_empty]; omega
    obtain ⟨hi0T', hd, hE⟩ := Finset.mem_filter.1 hi0
    have hi0T := hT'T hi0T'
    have hd0 : d ≠ 0 := hd ▸ Int.natAbs_ne_zero.2 (hQ0 i0 hi0T)
    have hAT : ∀ i ∈ A, i ∈ T := fun i hi => hT'T (Finset.mem_filter.1 hi).1
    have hAf : ∀ i ∈ A, f i = E := fun i hi => (Finset.mem_filter.1 hi).2.2
    refine card_kept_same_field_le_six E (hE ▸ hf2 i0 hi0T) (hE ▸ himag i0 hi0T) Λ ω hωp A P Q
      α β d (fun i hi => hP i (hAT i hi)) (fun i hi => hQ i (hAT i hi))
      (fun i hi => hirr i (hAT i hi)) (fun i hi => (Finset.mem_filter.1 hi).2.1) hd0
      (fun q hq hqd => hΛ i0 hi0T q hq (Int.natCast_dvd.2 (hd ▸ hqd)))
      (fun i hi => hAf i hi ▸ hαf i) (fun i hi => hAf i hi ▸ hβf i (hAT i hi))
      (fun i hi => hkept i (Finset.mem_filter.1 hi).1) (hinj.mono fun i hi => hAT i hi)
  -- les corps d'une partie en égalité croisée sont des sous-corps quadratiques de `ℚ(w)`
  have hΦ' : ∀ S ∈ T'.powersetCard k, ∀ S' ∈ T'.powersetCard k,
      (∏ i ∈ S, α i) * (∏ i ∈ S', β i) = (∏ i ∈ S', α i) * (∏ i ∈ S, β i) →
        ∀ j ∈ S', f j ∈ Φ S := by
    intro S hS S' hS' hcross j hj
    have hSS := (Finset.mem_powersetCard.1 hS).1
    have hSS' := (Finset.mem_powersetCard.1 hS').1
    have hU : ∀ i ∈ S ∪ S', i ∈ T := fun i hi =>
      hT'T ((Finset.mem_union.1 hi).elim (fun h => hSS h) (fun h => hSS' h))
    refine hΦ S (hSS.trans hT'T) (f j) (hf2 j (hT'T (hSS' hj))) ?_
    exact adjoin_le_of_cross S S' P Q α β (fun i hi => hP i (hT'T (hSS' hi)))
      (fun i hi => hQ i (hU i hi)) (fun i hi => hQ0 i (hU i hi)) Λ ω hωp
      (fun i hi => hkept i (hSS' hi)) (fun i hi => hfac i (hT'T (hSS' hi))) hcross j hj
  have hΦρ' : ∀ S ∈ T'.powersetCard k, (Φ S).card ≤ ρ := fun S hS =>
    hΦρ S (Finset.powersetCard_mono hT'T hS)
  have hδ' : ∀ S ∈ T'.powersetCard k, (∏ i ∈ S, (Q i).natAbs).divisors.card ≤ δ := fun S hS =>
    hδ S (Finset.powersetCard_mono hT'T hS)
  have hr := card_cross_le_labels T' α β Q f (fun i hi => hQ0 i (hT'T hi)) H 6 hm k ρ δ Φ
    hΦρ' hΦ' hδ'
  refine ⟨T', hT'T, hcard, ?_⟩
  exact choose_le_of_lucas_lines_any 𝔓 hp hp𝔓 hK hn T' k P Q α β
    (fun i hi => hP i (hT'T hi)) (fun i hi => hQ i (hT'T hi))
    (fun i hi => hU i (hT'T hi)) f (fun i hi => (hf2 i (hT'T hi)).le)
    (fun i _ => hαf i) (fun i hi => hβf i (hT'T hi))
    (fun i hi => hβ i (hT'T hi)) c hc (fun i hi => hα' i (hT'T hi))
    (fun i hi => hβ' i (hT'T hi)) hlt _ hr

end General

/-! ## Borne `ρ` : sous-corps de `ℚ(w)` -/

section BorneRho

variable {L : Type*} [Field L] [NumberField L]

/-- **Les sous-corps d'un corps `M` de degré `d`** (dans `L` galoisien) sont en nombre fini, au
plus `2^d` : `E ↦ Fix(E)` est injectif (Galois) et `Fix(E)` est une réunion de classes de
`Fix(M)`, dont il y a `[G : Fix(M)] = d`. -/
theorem ncard_subfields_le [IsGalois ℚ L] (M : IntermediateField ℚ L) :
    {E : IntermediateField ℚ L | E ≤ M}.Finite ∧
      {E : IntermediateField ℚ L | E ≤ M}.ncard ≤ 2 ^ Module.finrank ℚ M := by
  classical
  set H0 := M.fixingSubgroup
  let Ψ : IntermediateField ℚ L → Set ((L ≃ₐ[ℚ] L) ⧸ H0) :=
    fun E => (QuotientGroup.mk : (L ≃ₐ[ℚ] L) → (L ≃ₐ[ℚ] L) ⧸ H0) '' (E.fixingSubgroup : Set _)
  have hinj : Set.InjOn Ψ {E : IntermediateField ℚ L | E ≤ M} := by
    intro E1 hE1 E2 hE2 h
    have key : ∀ {E E' : IntermediateField ℚ L}, E' ≤ M → Ψ E = Ψ E' →
        E.fixingSubgroup ≤ E'.fixingSubgroup := by
      intro E E' hE' hΨ σ hσ
      have : (σ : (L ≃ₐ[ℚ] L) ⧸ H0) ∈ Ψ E' := hΨ ▸ ⟨σ, hσ, rfl⟩
      obtain ⟨τ, hτ, hτσ⟩ := this
      have hmem : τ⁻¹ * σ ∈ H0 := QuotientGroup.eq.1 hτσ
      have hH0 : H0 ≤ E'.fixingSubgroup := IntermediateField.fixingSubgroup_le hE'
      have := E'.fixingSubgroup.mul_mem hτ (hH0 hmem)
      rwa [mul_inv_cancel_left] at this
    have hfix : E1.fixingSubgroup = E2.fixingSubgroup :=
      le_antisymm (key hE2 h) (key hE1 h.symm)
    rw [← IsGalois.fixedField_fixingSubgroup E1, ← IsGalois.fixedField_fixingSubgroup E2, hfix]
  have hfin : {E : IntermediateField ℚ L | E ≤ M}.Finite :=
    Set.Finite.of_finite_image (Set.toFinite _) hinj
  refine ⟨hfin, ?_⟩
  have hcard : Nat.card (Set ((L ≃ₐ[ℚ] L) ⧸ H0)) = 2 ^ Module.finrank ℚ M := by
    have hidx : Module.finrank ℚ M = H0.index := IntermediateField.finrank_eq_fixingSubgroup_index L M
    rw [hidx, Subgroup.index, Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
  calc {E : IntermediateField ℚ L | E ≤ M}.ncard
      = (Ψ '' {E : IntermediateField ℚ L | E ≤ M}).ncard := hinj.ncard_image.symm
    _ ≤ (Set.univ : Set (Set ((L ≃ₐ[ℚ] L) ⧸ H0))).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = 2 ^ Module.finrank ℚ M := by rw [Set.ncard_univ, hcard]

/-- `[ℚ(w) : ℚ] ≤ 2^|S|` pour `w = ∏_S α_i/β_i`, `α_i, β_i` dans des corps de degré `≤ 2`. -/
theorem finrank_adjoin_prod_le {ι : Type*} (S : Finset ι) (f : ι → IntermediateField ℚ L)
    (a b : ι → L) (hf : ∀ i ∈ S, Module.finrank ℚ (f i) ≤ 2) (ha : ∀ i ∈ S, a i ∈ f i)
    (hb : ∀ i ∈ S, b i ∈ f i) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {∏ i ∈ S, a i / b i}) ≤ 2 ^ S.card := by
  classical
  have hle : IntermediateField.adjoin ℚ {∏ i ∈ S, a i / b i} ≤ S.sup f := by
    rw [IntermediateField.adjoin_simple_le_iff]
    refine (S.sup f).prod_mem fun i hi => (S.sup f).div_mem ?_ ?_
    · exact (Finset.le_sup (f := f) hi) (ha i hi)
    · exact (Finset.le_sup (f := f) hi) (hb i hi)
  exact (IntermediateField.finrank_le_of_le_right hle).trans (finrank_sup_le_two_pow f S hf)

/-- **Le lemme des produits, forme sans hypothèse sur `ρ`.** Mêmes hypothèses que
`choose_le_of_lucas_lines_general`, sans `Φ, ρ` : `ρ = 2^(2^k)` est démontré
(`ncard_subfields_le`, `finrank_adjoin_prod_le`). Conclusion :
`C(|T'|, k) ≤ (6 · 2^(2^k) · δ)^k · n` avec `|T| ≤ 2^t |T'|`. -/
theorem choose_le_of_lucas_lines_closed {ι : Type*} [IsGalois ℚ L]
    (𝔓 : Ideal (𝓞 L)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime) (hp𝔓 : (p : 𝓞 L) ∈ 𝔓)
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 L) ∉ 𝔓)
    (T : Finset ι) (k : ℕ) (P Q : ι → ℤ) (α β : ι → 𝓞 L)
    (hP : ∀ i ∈ T, α i + β i = (P i : 𝓞 L)) (hQ : ∀ i ∈ T, α i * β i = (Q i : 𝓞 L))
    (hPQ : ∀ i ∈ T, IsCoprime (P i) (Q i))
    (hirr : ∀ i ∈ T, ((α i : 𝓞 L) : L) ∉ (algebraMap ℚ L).range)
    (himag : ∀ i ∈ T, NumberField.InfinitePlace.nrRealPlaces
      (IntermediateField.adjoin ℚ {(α i : L)}) = 0)
    (hQ0 : ∀ i ∈ T, Q i ≠ 0) (hQ1 : ∀ i ∈ T, (Q i).natAbs ≠ 1) (hinj : Set.InjOn α T)
    (hU : ∀ i ∈ T, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U (P i) (Q i) n)
    (hβ : ∀ i ∈ T, β i ∉ 𝔓)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ T, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (α i : L)‖ ≤ c)
    (hβ' : ∀ i ∈ T, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (β i : L)‖ ≤ c)
    (hlt : (2 * c ^ (2 * k)) ^ 4 ^ k < ((p ^ K : ℕ) : ℝ))
    (Λ : Finset ℕ) (hΛp : ∀ ℓ ∈ Λ, ℓ.Prime) (Sl : ℕ → Finset (Ideal (𝓞 L)))
    (hSl : ∀ ℓ ∈ Λ, ∀ 𝔩, 𝔩 ∈ Sl ℓ ↔ 𝔩.IsMaximal ∧ (ℓ : 𝓞 L) ∈ 𝔩)
    (hΛ : ∀ i ∈ T, ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q i → q ∈ Λ)
    (t : ℕ) (ht : ∀ i ∈ T, (Λ.filter (fun ℓ : ℕ => (ℓ : ℤ) ∣ Q i)).card ≤ t)
    (δ : ℕ) (hδ : ∀ S ∈ T.powersetCard k, (∏ i ∈ S, (Q i).natAbs).divisors.card ≤ δ) :
    ∃ T' ⊆ T, T.card ≤ 2 ^ t * T'.card ∧
      T'.card.choose k ≤ (6 * 2 ^ (2 ^ k) * δ) ^ k * n := by
  classical
  have hPL : ∀ i ∈ T, (α i : L) + β i = P i := fun i hi => by
    have := congrArg (algebraMap (𝓞 L) L) (hP i hi); simpa using this
  have hQL : ∀ i ∈ T, (α i : L) * β i = Q i := fun i hi => by
    have := congrArg (algebraMap (𝓞 L) L) (hQ i hi); simpa using this
  let f : ι → IntermediateField ℚ L := fun i => IntermediateField.adjoin ℚ {(α i : L)}
  have hαf : ∀ i, (α i : L) ∈ f i := fun i => IntermediateField.mem_adjoin_simple_self ℚ _
  have hβf : ∀ i ∈ T, (β i : L) ∈ f i := fun i hi => by
    have : (β i : L) = P i - α i := by rw [← hPL i hi]; ring
    rw [this]
    exact (f i).sub_mem (by simpa using (f i).intCast_mem (P i)) (hαf i)
  let wS : Finset ι → L := fun S => ∏ i ∈ S, (α i : L) / β i
  let Φ : Finset ι → Finset (IntermediateField ℚ L) := fun S =>
    (ncard_subfields_le (IntermediateField.adjoin ℚ {wS S})).1.toFinset
  refine choose_le_of_lucas_lines_general 𝔓 hp hp𝔓 hK hn T k P Q α β hP hQ hPQ hirr himag hQ0 hQ1
    hinj hU hβ c hc hα' hβ' hlt Λ hΛp Sl hSl hΛ t ht (2 ^ (2 ^ k)) Φ ?_ ?_ δ hδ
  · intro S _ E _ hE
    simp only [Φ, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact hE
  · intro S hS
    obtain ⟨hST, hSk⟩ := Finset.mem_powersetCard.1 hS
    have h1 := (ncard_subfields_le (IntermediateField.adjoin ℚ {wS S})).2
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ {wS S}) ≤ 2 ^ k := by
      rw [← hSk]
      exact finrank_adjoin_prod_le S f (fun i => (α i : L)) (fun i => (β i : L))
        (fun i hi => (finrank_adjoin_eq_two (P i) (Q i) _ _ (hPL i (hST hi)) (hQL i (hST hi))
          (hirr i (hST hi))).le) (fun i _ => hαf i) (fun i hi => hβf i (hST hi))
    rw [Set.ncard_eq_toFinset_card _ (ncard_subfields_le _).1] at h1
    exact h1.trans (Nat.pow_le_pow_right two_pos h2)

end BorneRho

/-! ## Borne des diviseurs -/

section Diviseurs

theorem succ_pow_le (a m : ℕ) (hm : 1 ≤ m) : (a + 1) ^ m ≤ m ^ m * 2 ^ a := by
  set q := a / m
  have h1 : a + 1 ≤ m * (q + 1) := by
    have h := Nat.lt_div_mul_add (a := a) (b := m) (by omega)
    calc a + 1 ≤ q * m + m := h
      _ = m * (q + 1) := by ring
  have h2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have h3 : q * m ≤ a := Nat.div_mul_le_self a m
  calc (a + 1) ^ m ≤ (m * (q + 1)) ^ m := Nat.pow_le_pow_left h1 m
    _ = m ^ m * (q + 1) ^ m := mul_pow _ _ _
    _ ≤ m ^ m * (2 ^ q) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 m)
    _ = m ^ m * 2 ^ (q * m) := by rw [← pow_mul]
    _ ≤ m ^ m * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h3)

theorem succ_pow_le_of_large (a m p : ℕ) (hp : 2 ^ m ≤ p) : (a + 1) ^ m ≤ p ^ a := by
  calc (a + 1) ^ m ≤ (2 ^ a) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self m
    _ = (2 ^ m) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ p ^ a := Nat.pow_le_pow_left hp a

open Finset in
/-- **Borne des diviseurs.** `d(n)^m ≤ m^(m·2^m) · n`, donc `d(n) ≤ C_m n^(1/m)`. -/
theorem card_divisors_pow_le (n m : ℕ) (hn : n ≠ 0) (hm : 1 ≤ m) :
    (#n.divisors) ^ m ≤ m ^ (m * 2 ^ m) * n := by
  classical
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  set c : ℕ → ℕ := fun p => if p < 2 ^ m then m ^ m else 1
  have hfac : ∀ p ∈ n.primeFactors, (n.factorization p + 1) ^ m ≤ c p * p ^ n.factorization p := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < 2 ^ m
    · simp only [c, if_pos hsmall]
      exact (succ_pow_le _ m hm).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _))
    · simp only [c, if_neg hsmall, one_mul]
      exact succ_pow_le_of_large _ m p (by omega)
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have hc : ∏ p ∈ n.primeFactors, c p ≤ m ^ (m * 2 ^ m) := by
    have hsplit : ∏ p ∈ n.primeFactors, c p =
        (m ^ m) ^ (n.primeFactors.filter (· < 2 ^ m)).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hsplit, pow_mul]
    apply Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega))
    calc (n.primeFactors.filter (· < 2 ^ m)).card ≤ (Finset.range (2 ^ m)).card :=
          Finset.card_le_card fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2
      _ = 2 ^ m := Finset.card_range _
  calc ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ m
      ≤ ∏ p ∈ n.primeFactors, c p * p ^ n.factorization p := Finset.prod_le_prod hfac
    _ = (∏ p ∈ n.primeFactors, c p) * ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_mul_distrib
    _ ≤ m ^ (m * 2 ^ m) * n := by rw [hprod]; exact Nat.mul_le_mul_right _ hc

open Finset in
/-- `2^ω(n) ≤ d(n)`. -/
theorem two_pow_card_primeFactors_le (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ #n.divisors := by
  rw [Nat.card_divisors hn, ← Finset.prod_const]
  exact Finset.prod_le_prod fun p hp => by
    have := (Nat.mem_primeFactors.1 hp)
    have : 1 ≤ n.factorization p := (Nat.Prime.factorization_pos_of_dvd this.1 hn this.2.1)
    omega

end Diviseurs

/-! ## Forme analytique : `|T| ≪ n^(1/k) X^(o(1))` -/

section FormeAnalytique

variable {L : Type*} [Field L] [NumberField L]

/-- Les idéaux maximaux de `𝓞 L` au-dessus d'un premier `ℓ` sont en nombre fini. -/
theorem finite_maximal_over {ℓ : ℕ} (hℓ : ℓ.Prime) :
    {𝔩 : Ideal (𝓞 L) | 𝔩.IsMaximal ∧ (ℓ : 𝓞 L) ∈ 𝔩}.Finite := by
  have hI : Ideal.span {(ℓ : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ.ne_zero
  refine ((Ideal.finite_factors hI).image IsDedekindDomain.HeightOneSpectrum.asIdeal).subset ?_
  rintro 𝔩 ⟨hmax, hm⟩
  have hbot : 𝔩 ≠ ⊥ := by
    intro hb; rw [hb] at hm
    exact (by exact_mod_cast hℓ.ne_zero : (ℓ : 𝓞 L) ≠ 0) ((Submodule.mem_bot _).1 hm)
  refine ⟨⟨𝔩, hmax.isPrime, hbot⟩, ?_, rfl⟩
  show 𝔩 ∣ Ideal.span {(ℓ : 𝓞 L)}
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hm

/-- `Y^k ≤ 2^k (k^k + k!) A^k n` dès que `(Y + 1 − k)^k ≤ k! A^k n`, `A, n ≥ 1`. -/
theorem pow_le_of_shift (k Y A n : ℕ) (hA : 1 ≤ A) (hn : 1 ≤ n)
    (h : (Y + 1 - k) ^ k ≤ k.factorial * (A ^ k * n)) :
    Y ^ k ≤ 2 ^ k * (k ^ k + k.factorial) * A ^ k * n := by
  set Z := Y + 1 - k
  have hY : Y ≤ 2 * max k Z := by omega
  have h1 : Y ^ k ≤ 2 ^ k * (k ^ k + Z ^ k) := by
    calc Y ^ k ≤ (2 * max k Z) ^ k := Nat.pow_le_pow_left hY k
      _ = 2 ^ k * (max k Z) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (k ^ k + Z ^ k) := by
          apply Nat.mul_le_mul_left
          rcases le_total k Z with hkZ | hkZ
          · rw [max_eq_right hkZ]; omega
          · rw [max_eq_left hkZ]; omega
  have hAn : 1 ≤ A ^ k * n := Nat.one_le_iff_ne_zero.2 (by positivity)
  calc Y ^ k ≤ 2 ^ k * (k ^ k + Z ^ k) := h1
    _ ≤ 2 ^ k * (k ^ k * (A ^ k * n) + k.factorial * (A ^ k * n)) := by
        apply Nat.mul_le_mul_left
        exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hAn) h
    _ = 2 ^ k * (k ^ k + k.factorial) * A ^ k * n := by ring

/-- **Le lemme des produits, forme analytique.** Mêmes hypothèses que
`choose_le_of_lucas_lines_closed`, sans `Λ, t, δ`, avec `|Q_i| ≤ X`. Pour tout `m ≥ 1` :
`|T|^(k m) ≤ C(k, m) · X^(k(k+1)) · n^m`, soit `|T| ≤ C' n^(1/k) X^((k+1)/m)` : comme `m` est
arbitraire, `|T| ≪_{k,ε} n^(1/k) X^ε`. -/
theorem card_pow_le_of_lucas_lines {ι : Type*} [IsGalois ℚ L]
    (𝔓 : Ideal (𝓞 L)) [h𝔓 : 𝔓.IsMaximal] {p : ℕ} (hp : p.Prime) (hp𝔓 : (p : 𝓞 L) ∈ 𝔓)
    {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : (n : 𝓞 L) ∉ 𝔓)
    (T : Finset ι) (k : ℕ) (P Q : ι → ℤ) (α β : ι → 𝓞 L)
    (hP : ∀ i ∈ T, α i + β i = (P i : 𝓞 L)) (hQ : ∀ i ∈ T, α i * β i = (Q i : 𝓞 L))
    (hPQ : ∀ i ∈ T, IsCoprime (P i) (Q i))
    (hirr : ∀ i ∈ T, ((α i : 𝓞 L) : L) ∉ (algebraMap ℚ L).range)
    (himag : ∀ i ∈ T, NumberField.InfinitePlace.nrRealPlaces
      (IntermediateField.adjoin ℚ {(α i : L)}) = 0)
    (hQ0 : ∀ i ∈ T, Q i ≠ 0) (hQ1 : ∀ i ∈ T, (Q i).natAbs ≠ 1) (hinj : Set.InjOn α T)
    (hU : ∀ i ∈ T, (p : ℤ) ^ K ∣ Atlas.LucasWieferich.U (P i) (Q i) n)
    (hβ : ∀ i ∈ T, β i ∉ 𝔓)
    (c : ℝ) (hc : 1 ≤ c)
    (hα' : ∀ i ∈ T, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (α i : L)‖ ≤ c)
    (hβ' : ∀ i ∈ T, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (β i : L)‖ ≤ c)
    (hlt : (2 * c ^ (2 * k)) ^ 4 ^ k < ((p ^ K : ℕ) : ℝ))
    (hk : 1 ≤ k) (hn1 : 1 ≤ n) (X : ℕ) (hX : 1 ≤ X) (hQX : ∀ i ∈ T, (Q i).natAbs ≤ X)
    (m : ℕ) (hm : 1 ≤ m) :
    T.card ^ (k * m) ≤ (m ^ (m * 2 ^ m)) ^ (2 * k) * (2 ^ k * (k ^ k + k.factorial)) ^ m *
      (6 * 2 ^ (2 ^ k)) ^ (m * k) * X ^ (k * (k + 1)) * n ^ m := by
  classical
  set Cm := m ^ (m * 2 ^ m)
  have hCm : 1 ≤ Cm := Nat.one_le_pow _ _ (by omega)
  -- données arithmétiques
  let Λ : Finset ℕ := T.biUnion (fun i => (Q i).natAbs.primeFactors)
  have hΛp : ∀ ℓ ∈ Λ, ℓ.Prime := by
    intro ℓ hℓ
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hℓ
    exact Nat.prime_of_mem_primeFactors hi
  have hΛ : ∀ i ∈ T, ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q i → q ∈ Λ := fun i hi q hq hdvd =>
    Finset.mem_biUnion.2 ⟨i, hi, Nat.mem_primeFactors.2
      ⟨hq, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 (hQ0 i hi)⟩⟩
  let Sl : ℕ → Finset (Ideal (𝓞 L)) := fun ℓ =>
    if h : ℓ.Prime then (finite_maximal_over (L := L) h).toFinset else ∅
  have hSl : ∀ ℓ ∈ Λ, ∀ 𝔩, 𝔩 ∈ Sl ℓ ↔ 𝔩.IsMaximal ∧ (ℓ : 𝓞 L) ∈ 𝔩 := by
    intro ℓ hℓ 𝔩
    simp only [Sl, dite_eq_left_of_eq_true (eq_true (hΛp ℓ hℓ)), Set.Finite.mem_toFinset,
      Set.mem_setOf_eq]
  let t := T.sup (fun i => (Q i).natAbs.primeFactors.card)
  have ht : ∀ i ∈ T, (Λ.filter (fun ℓ : ℕ => (ℓ : ℤ) ∣ Q i)).card ≤ t := by
    intro i hi
    refine le_trans (Finset.card_le_card fun ℓ hℓ => ?_) (Finset.le_sup (f := fun i =>
      (Q i).natAbs.primeFactors.card) hi)
    obtain ⟨hℓΛ, hdvd⟩ := Finset.mem_filter.1 hℓ
    exact Nat.mem_primeFactors.2 ⟨hΛp ℓ hℓΛ, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 (hQ0 i hi)⟩
  let δ := max 1 ((T.powersetCard k).sup (fun S => (∏ i ∈ S, (Q i).natAbs).divisors.card))
  have hδ : ∀ S ∈ T.powersetCard k, (∏ i ∈ S, (Q i).natAbs).divisors.card ≤ δ := fun S hS =>
    le_max_of_le_right (Finset.le_sup (f := fun S => (∏ i ∈ S, (Q i).natAbs).divisors.card) hS)
  obtain ⟨T', -, hcard, hch⟩ := choose_le_of_lucas_lines_closed 𝔓 hp hp𝔓 hK hn T k P Q α β hP hQ
    hPQ hirr himag hQ0 hQ1 hinj hU hβ c hc hα' hβ' hlt Λ hΛp Sl hSl hΛ t ht δ hδ
  -- bornes analytiques
  have h2t : (2 ^ t) ^ m ≤ Cm * X := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · have : t = 0 := by simp [t, hT]
      rw [this]; simp; nlinarith
    obtain ⟨i, hi, hti⟩ := Finset.exists_mem_eq_sup T hT (fun i => (Q i).natAbs.primeFactors.card)
    have hQ0' : (Q i).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (hQ0 i hi)
    calc (2 ^ t) ^ m ≤ ((Q i).natAbs.divisors.card) ^ m := by
          rw [show t = (Q i).natAbs.primeFactors.card from hti]
          exact Nat.pow_le_pow_left (two_pow_card_primeFactors_le _ hQ0') m
      _ ≤ Cm * (Q i).natAbs := card_divisors_pow_le _ m hQ0' hm
      _ ≤ Cm * X := Nat.mul_le_mul_left _ (hQX i hi)
  have hδm : δ ^ m ≤ Cm * X ^ k := by
    have hX1 : 1 ≤ Cm * X ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    rcases (T.powersetCard k).eq_empty_or_nonempty with hT | hT
    · have : δ = 1 := by simp [δ, hT]
      rw [this, one_pow]; exact hX1
    obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_sup _ hT
      (fun S => (∏ i ∈ S, (Q i).natAbs).divisors.card)
    obtain ⟨hST, hSk⟩ := Finset.mem_powersetCard.1 hS
    have hN0 : ∏ i ∈ S, (Q i).natAbs ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => Int.natAbs_ne_zero.2 (hQ0 i (hST hi))
    have hNX : ∏ i ∈ S, (Q i).natAbs ≤ X ^ k := by
      rw [← hSk, ← Finset.prod_const]
      exact Finset.prod_le_prod fun i hi => hQX i (hST hi)
    rcases le_total 1 ((T.powersetCard k).sup (fun S => (∏ i ∈ S, (Q i).natAbs).divisors.card))
      with h1 | h1
    · have : δ = (∏ i ∈ S, (Q i).natAbs).divisors.card := by simp only [δ, max_eq_right h1, hSeq]
      rw [this]
      exact (card_divisors_pow_le _ m hN0 hm).trans (Nat.mul_le_mul_left _ hNX)
    · have : δ = 1 := max_eq_left h1
      rw [this, one_pow]; exact hX1
  -- conversion
  set A := 6 * 2 ^ (2 ^ k) * δ
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hY := pow_le_of_shift k T'.card A n hA hn1
    (pow_le_of_choose_le _ _ _ (by rw [mul_pow] at hch ⊢; simpa [mul_pow] using hch))
  have hT1 : T.card ^ k ≤ (2 ^ t) ^ k * (2 ^ k * (k ^ k + k.factorial) * A ^ k * n) := by
    calc T.card ^ k ≤ (2 ^ t * T'.card) ^ k := Nat.pow_le_pow_left hcard k
      _ = (2 ^ t) ^ k * T'.card ^ k := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hY
  have hAm : A ^ m ≤ (6 * 2 ^ (2 ^ k)) ^ m * (Cm * X ^ k) := by
    rw [mul_pow]; exact Nat.mul_le_mul_left _ hδm
  generalize 2 ^ k * (k ^ k + k.factorial) = B at hT1 ⊢
  calc T.card ^ (k * m) = (T.card ^ k) ^ m := pow_mul _ _ _
    _ ≤ ((2 ^ t) ^ k * (B * A ^ k * n)) ^ m := Nat.pow_le_pow_left hT1 m
    _ = ((2 ^ t) ^ m) ^ k * B ^ m * (A ^ m) ^ k * n ^ m := by ring
    _ ≤ (Cm * X) ^ k * B ^ m *
          ((6 * 2 ^ (2 ^ k)) ^ m * (Cm * X ^ k)) ^ k * n ^ m := by
        gcongr
    _ = Cm ^ (2 * k) * B ^ m *
          (6 * 2 ^ (2 ^ k)) ^ (m * k) * X ^ (k * (k + 1)) * n ^ m := by ring

end FormeAnalytique

end Atlas.ProductLemma

