/-
Atlas des no-go — fiche FA26 : verrou formel du « théorème 1/p ».

Énoncé (p premier impair, U_n(P,Q) suite de Lucas, D = P² − 4Q, τ rang d'apparition de p) :
pour toute classe (P₀,Q₀) mod p avec p ∤ Q₀·D₀, exactement p des p² relèvements
(P,Q) mod p² vérifient U_τ(P,Q) ≡ 0 mod p² (« Lucas–Wieferich »). Proportion : 1/p.
Généralisation : modulo p^(j+1), exactement p^j des p^(2j) relèvements ; proportion p^(−j).

Résultat connu : Riasat, arXiv 2611.20650, Th. 1.3 et Cor. 5.1.
Preuve informelle : notes/FA26_preuve_proportion_LW.md.
Preuve complète : aucune lacune, aucun axiome ajouté (propext, Classical.choice, Quot.sound).
-/
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Atlas.LucasWieferich

open Polynomial

/-! ## Suite de Lucas et sa dérivée en P -/

section Suite

variable {R : Type*} [CommRing R]

/-- Suite de Lucas : U₀ = 0, U₁ = 1, U_{n+2} = P·U_{n+1} − Q·U_n. -/
def U (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | (n + 2) => P * U P Q (n + 1) - Q * U P Q n

/-- Dérivée formelle de U_n par rapport à P. -/
def dU (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 0
  | (n + 2) => U P Q (n + 1) + P * dU P Q (n + 1) - Q * dU P Q n

@[simp] theorem U_zero (P Q : R) : U P Q 0 = 0 := rfl
@[simp] theorem U_one (P Q : R) : U P Q 1 = 1 := rfl
theorem U_add_two (P Q : R) (n : ℕ) :
    U P Q (n + 2) = P * U P Q (n + 1) - Q * U P Q n := rfl
@[simp] theorem dU_zero (P Q : R) : dU P Q 0 = 0 := rfl
@[simp] theorem dU_one (P Q : R) : dU P Q 1 = 0 := rfl
theorem dU_add_two (P Q : R) (n : ℕ) :
    dU P Q (n + 2) = U P Q (n + 1) + P * dU P Q (n + 1) - Q * dU P Q n := rfl

/-- Récurrence à deux pas. -/
theorem two_step {p : ℕ → Prop} (h0 : p 0) (h1 : p 1)
    (h : ∀ n, p n → p (n + 1) → p (n + 2)) : ∀ n, p n := by
  intro n
  have : p n ∧ p (n + 1) := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ k ih => exact ⟨ih.2, h k ih.1 ih.2⟩
  exact this.1

theorem map_U {S : Type*} [CommRing S] (f : R →+* S) (P Q : R) (n : ℕ) :
    f (U P Q n) = U (f P) (f Q) n := by
  refine two_step (p := fun n => f (U P Q n) = U (f P) (f Q) n) ?_ ?_ ?_ n
  · simp
  · simp
  · intro n h0 h1
    rw [U_add_two, U_add_two, map_sub, map_mul, map_mul, h0, h1]

theorem map_dU {S : Type*} [CommRing S] (f : R →+* S) (P Q : R) (n : ℕ) :
    f (dU P Q n) = dU (f P) (f Q) n := by
  refine two_step (p := fun n => f (dU P Q n) = dU (f P) (f Q) n) ?_ ?_ ?_ n
  · simp
  · simp
  · intro n h0 h1
    rw [dU_add_two, dU_add_two, map_sub, map_add, map_mul, map_mul, h0, h1, map_U]

/-- Formule de Binet sans division : (a − b)·U_n(a+b, ab) = aⁿ − bⁿ. -/
theorem binet (a b : R) (n : ℕ) : (a - b) * U (a + b) (a * b) n = a ^ n - b ^ n := by
  refine two_step (p := fun n => (a - b) * U (a + b) (a * b) n = a ^ n - b ^ n) ?_ ?_ ?_ n
  · simp
  · simp
  · intro n h0 h1
    rw [U_add_two]
    linear_combination (a + b) * h1 - (a * b) * h0

/-- Identité de Cassini : U_{n+1}² − P·U_n·U_{n+1} + Q·U_n² = Qⁿ. -/
theorem cassini (P Q : R) (n : ℕ) :
    U P Q (n + 1) ^ 2 - P * U P Q n * U P Q (n + 1) + Q * U P Q n ^ 2 = Q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [U_add_two]
    linear_combination Q * ih

/-- Identité de la dérivée : D·∂U_n/∂P = 2n·U_{n+1} − (n+1)·P·U_n, avec D = P² − 4Q. -/
theorem dU_identity (P Q : R) (n : ℕ) :
    (P ^ 2 - 4 * Q) * dU P Q n = 2 * (n : R) * U P Q (n + 1) - ((n : R) + 1) * P * U P Q n := by
  refine two_step (p := fun n => (P ^ 2 - 4 * Q) * dU P Q n
      = 2 * (n : R) * U P Q (n + 1) - ((n : R) + 1) * P * U P Q n) ?_ ?_ ?_ n
  · simp
  · simp [U_add_two]
    ring
  · intro n h0 h1
    have e2 : U P Q (n + 2) = P * U P Q (n + 1) - Q * U P Q n := rfl
    have e3 : U P Q (n + 3) = P * U P Q (n + 2) - Q * U P Q (n + 1) := rfl
    have d2 : dU P Q (n + 2) = U P Q (n + 1) + P * dU P Q (n + 1) - Q * dU P Q n := rfl
    have h1' : (P ^ 2 - 4 * Q) * dU P Q (n + 1)
        = 2 * ((n + 1 : ℕ) : R) * U P Q (n + 2) - (((n + 1 : ℕ) : R) + 1) * P * U P Q (n + 1) := h1
    show (P ^ 2 - 4 * Q) * dU P Q (n + 2)
        = 2 * ((n + 2 : ℕ) : R) * U P Q (n + 3) - (((n + 2 : ℕ) : R) + 1) * P * U P Q (n + 2)
    rw [e2] at h1'
    rw [d2, e3, e2]
    push_cast at h1' ⊢
    linear_combination P * h1' - Q * h0

/-- Développement de Taylor à l'ordre 1 : U_n(P+h) = U_n(P) + h·∂U_n(P) + h²·k. -/
theorem taylor (P h Q : R) (n : ℕ) :
    ∃ k, U (P + h) Q n = U P Q n + h * dU P Q n + h ^ 2 * k := by
  refine two_step (p := fun n => ∃ k, U (P + h) Q n = U P Q n + h * dU P Q n + h ^ 2 * k)
    ?_ ?_ ?_ n
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · rintro n ⟨k0, e0⟩ ⟨k1, e1⟩
    refine ⟨dU P Q (n + 1) + (P + h) * k1 - Q * k0, ?_⟩
    rw [U_add_two, U_add_two, dU_add_two, e0, e1]
    ring

/-- τ est le rang d'apparition : plus petit indice n > 0 avec U_n = 0. -/
def IsRank (P Q : R) (τ : ℕ) : Prop :=
  0 < τ ∧ U P Q τ = 0 ∧ ∀ m, 0 < m → m < τ → U P Q m ≠ 0

end Suite

/-! ## Le rang d'apparition existe (corps fini, Q ≠ 0) -/

section Rang

variable {k : Type*} [Field k]

theorem back (P Q : k) (hQ : Q ≠ 0) (d : ℕ) :
    ∀ i, U P Q i = U P Q (i + d) → U P Q (i + 1) = U P Q (i + d + 1) → U P Q d = 0 := by
  intro i
  induction i with
  | zero =>
    intro h _
    rw [zero_add] at h
    exact h.symm
  | succ i ih =>
    intro h1 h2
    have a1 : i + 1 + d = i + d + 1 := by omega
    have a2 : i + 1 + d + 1 = (i + d) + 2 := by omega
    rw [a1] at h1
    rw [a2, U_add_two] at h2
    have h2' : P * U P Q (i + 1) - Q * U P Q i
        = P * U P Q (i + d + 1) - Q * U P Q (i + d) := h2
    have h3 : Q * (U P Q i - U P Q (i + d)) = 0 := by linear_combination P * h1 - h2'
    have h4 : U P Q i = U P Q (i + d) := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hQ
      · exact sub_eq_zero.1 h
    exact ih h4 h1

theorem exists_zero [Finite k] (P Q : k) (hQ : Q ≠ 0) : ∃ n, 0 < n ∧ U P Q n = 0 := by
  have key : ∀ i j : ℕ, i < j → U P Q i = U P Q j → U P Q (i + 1) = U P Q (j + 1) →
      ∃ n, 0 < n ∧ U P Q n = 0 := by
    intro i j hij h1 h2
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    exact ⟨d, by omega, back P Q hQ d i h1 h2⟩
  obtain ⟨i, j, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (U P Q n, U P Q (n + 1)))
  have h1 : U P Q i = U P Q j := congrArg Prod.fst heq
  have h2 : U P Q (i + 1) = U P Q (j + 1) := congrArg Prod.snd heq
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h h1 h2
  · exact key j i h h1.symm h2.symm

/-- Le rang d'apparition existe. -/
theorem exists_rank [Finite k] (P Q : k) (hQ : Q ≠ 0) : ∃ τ, IsRank P Q τ := by
  classical
  have h := exists_zero P Q hQ
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro m hm hlt hU
  exact Nat.find_min h hlt ⟨hm, hU⟩

end Rang

/-! ## p ne divise pas τ ; la dérivée ne s'annule pas -/

section Derivee

variable (p : ℕ) [Fact p.Prime]

/-- En caractéristique p impaire : D·U_{pm} = D^k·U_m^p, où p + 1 = 2k. -/
theorem frobenius_U (P Q : ZMod p) (m k : ℕ) (hk : p + 1 = 2 * k) :
    (P ^ 2 - 4 * Q) * U P Q (p * m) = (P ^ 2 - 4 * Q) ^ k * U P Q m ^ p := by
  let f : (ZMod p)[X] := X ^ 2 - (C P * X - C Q)
  have hdeg : f.degree ≠ 0 := by
    have hlt : (C P * X - C Q : (ZMod p)[X]).degree < ((2 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_sub_le _ _) ?_
      rw [max_lt_iff]
      exact ⟨lt_of_le_of_lt (degree_C_mul_X_le P) (by exact_mod_cast (by norm_num : (1 : ℕ) < 2)),
        lt_of_le_of_lt degree_C_le (by exact_mod_cast (by norm_num : (0 : ℕ) < 2))⟩
    have : f.degree = ((2 : ℕ) : WithBot ℕ) := by
      show (X ^ 2 - (C P * X - C Q) : (ZMod p)[X]).degree = ((2 : ℕ) : WithBot ℕ)
      rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hlt), degree_X_pow]
    rw [this]
    exact_mod_cast (by norm_num : (2 : ℕ) ≠ 0)
  have hinj : Function.Injective (AdjoinRoot.of f) :=
    AdjoinRoot.of.injective_of_degree_ne_zero hdeg
  have : CharP (AdjoinRoot f) p :=
    charP_of_injective_algebraMap (R := ZMod p) (A := AdjoinRoot f)
      (by rw [AdjoinRoot.algebraMap_eq]; exact hinj) p
  have hroot : (AdjoinRoot.root f) ^ 2
      - (AdjoinRoot.of f P * AdjoinRoot.root f - AdjoinRoot.of f Q) = 0 := by
    have := AdjoinRoot.eval₂_root f
    simpa [f] using this
  generalize AdjoinRoot.root f = α at hroot
  generalize ho : AdjoinRoot.of f = o at hroot hinj
  obtain ⟨β, hβ⟩ : ∃ β, β = o P - α := ⟨_, rfl⟩
  have hs : α + β = o P := by rw [hβ]; ring
  have hpr : α * β = o Q := by rw [hβ]; linear_combination (-1 : AdjoinRoot f) * hroot
  have B : ∀ n, (α - β) * o (U P Q n) = α ^ n - β ^ n := by
    intro n
    have := binet α β n
    rw [hs, hpr, ← map_U] at this
    exact this
  have hδ : (α - β) ^ 2 = o (P ^ 2 - 4 * Q) := by
    have : o (P ^ 2 - 4 * Q) = (o P) ^ 2 - 4 * o Q := by
      rw [map_sub, map_pow, map_mul, map_ofNat]
    rw [this, ← hs, ← hpr]
    ring
  have h3 : α ^ (p * m) - β ^ (p * m) = (α ^ m - β ^ m) ^ p := by
    rw [sub_pow_char, ← pow_mul, ← pow_mul, mul_comm m p]
  apply hinj
  rw [map_mul, map_mul, map_pow, map_pow, ← hδ]
  calc (α - β) ^ 2 * o (U P Q (p * m))
      = (α - β) * ((α - β) * o (U P Q (p * m))) := by ring
    _ = (α - β) * ((α - β) * o (U P Q m)) ^ p := by rw [B, h3, B]
    _ = ((α - β) ^ 2) ^ k * o (U P Q m) ^ p := by
        rw [mul_pow, ← pow_mul, ← hk]
        ring

/-- p ne divise pas le rang d'apparition (p impair, p ∤ D). -/
theorem not_dvd_rank (hp2 : p ≠ 2) (P Q : ZMod p) (hD : P ^ 2 - 4 * Q ≠ 0) (τ : ℕ)
    (hτ : IsRank P Q τ) : ¬ p ∣ τ := by
  have hp : p.Prime := Fact.out
  rintro ⟨m, rfl⟩
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd hτ.1 (by simp)
    · exact h
  have hlt : m < p * m := by
    have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp.two_le
    omega
  have hUm := hτ.2.2 m hm hlt
  obtain ⟨k, hk⟩ : ∃ k, p + 1 = 2 * k := by
    rcases hp.eq_two_or_odd' with h | ⟨j, hj⟩
    · exact absurd h hp2
    · exact ⟨j + 1, by omega⟩
  have key := frobenius_U p P Q m k hk
  rw [hτ.2.1, mul_zero] at key
  exact mul_ne_zero (pow_ne_zero k hD) (pow_ne_zero p hUm) key.symm

/-- La dérivée ∂U_τ/∂P ne s'annule pas modulo p. -/
theorem dU_ne_zero (hp2 : p ≠ 2) (P Q : ZMod p) (hQ : Q ≠ 0) (hD : P ^ 2 - 4 * Q ≠ 0)
    (τ : ℕ) (hτ : IsRank P Q τ) : dU P Q τ ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  have id := dU_identity P Q τ
  have hU := hτ.2.1
  have h1 : 2 * (τ : ZMod p) * U P Q (τ + 1) = 0 := by
    linear_combination (-1 : ZMod p) * id + (P ^ 2 - 4 * Q) * h0
      + (((τ : ZMod p) + 1) * P) * hU
  have hc := cassini P Q τ
  have hU1 : U P Q (τ + 1) ≠ 0 := by
    intro h
    rw [h, hU] at hc
    have : Q ^ τ = 0 := by rw [← hc]; ring
    exact pow_ne_zero τ hQ this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hτ0 : (τ : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact not_dvd_rank p hp2 P Q hD τ hτ h
  exact mul_ne_zero (mul_ne_zero h2 hτ0) hU1 h1

end Derivee

/-! ## Le pas de Hensel, dans un cadre abstrait

`π : R → k` réduction vers un corps, `ϖ` uniformisante avec ϖ² = 0
(modèle : R = ℤ/p², k = ℤ/p, ϖ = p). -/

section Hensel

variable {R k : Type*} [CommRing R] [Field k] (π : R →+* k) (ϖ : R)
  (hsq : ϖ * ϖ = 0) (hker : ∀ y, ϖ * y = 0 ↔ π y = 0)
  (hgen : ∀ y, π y = 0 → ∃ z, y = ϖ * z) (hsurj : Function.Surjective π)

include hsq hker hgen hsurj

/-- Pas de Hensel : si U_n(P₀,Q₀) = 0 et ∂U_n/∂P(P₀,Q₀) ≠ 0 dans k, alors pour chaque
relèvement Q de Q₀ il existe un unique relèvement P de P₀ avec U_n(P,Q) = 0 dans R. -/
theorem hensel_step {P₀ Q₀ : k} {n : ℕ} (hU : U P₀ Q₀ n = 0) (hd : dU P₀ Q₀ n ≠ 0)
    {Q : R} (hQ : π Q = Q₀) : ∃! P : R, π P = P₀ ∧ U P Q n = 0 := by
  obtain ⟨P₁, hP₁⟩ := hsurj P₀
  have hc : π (U P₁ Q n) = 0 := by rw [map_U, hP₁, hQ, hU]
  obtain ⟨c, hc'⟩ := hgen _ hc
  have hdπ : π (dU P₁ Q n) = dU P₀ Q₀ n := by rw [map_dU, hP₁, hQ]
  have expand : ∀ z, U (P₁ + ϖ * z) Q n = ϖ * (c + z * dU P₁ Q n) := by
    intro z
    obtain ⟨k', hk⟩ := taylor P₁ (ϖ * z) Q n
    rw [hk, hc']
    linear_combination (z ^ 2 * k') * hsq
  have zero_iff : ∀ z, U (P₁ + ϖ * z) Q n = 0 ↔ π z = -π c / dU P₀ Q₀ n := by
    intro z
    rw [expand, hker, map_add, map_mul, hdπ, eq_div_iff hd]
    constructor <;> intro h <;> linear_combination h
  obtain ⟨z₀, hz₀⟩ := hsurj (-π c / dU P₀ Q₀ n)
  have hπϖ : π ϖ = 0 := (hker ϖ).1 hsq
  refine ⟨P₁ + ϖ * z₀, ⟨by simp [hP₁, hπϖ], (zero_iff z₀).2 hz₀⟩, ?_⟩
  rintro P ⟨hP, hPU⟩
  obtain ⟨z, hz⟩ := hgen (P - P₁) (by rw [map_sub, hP, hP₁, sub_self])
  obtain rfl : P = P₁ + ϖ * z := by linear_combination hz
  have h1 := (zero_iff z).1 hPU
  have h2 : ϖ * (z - z₀) = 0 := (hker _).2 (by rw [map_sub, h1, hz₀, sub_self])
  linear_combination h2

/-- Chaque fibre de π a le cardinal de k. -/
theorem card_fiber (Q₀ : k) : Nat.card {Q : R // π Q = Q₀} = Nat.card k := by
  obtain ⟨Q₁, hQ₁⟩ := hsurj Q₀
  have hπϖ : π ϖ = 0 := (hker ϖ).1 hsq
  choose s hs using hsurj
  symm
  apply Nat.card_eq_of_bijective
    (fun t : k => (⟨Q₁ + ϖ * s t, by simp [hQ₁, hπϖ]⟩ : {Q : R // π Q = Q₀}))
  constructor
  · intro a b hab
    have h : Q₁ + ϖ * s a = Q₁ + ϖ * s b := congrArg Subtype.val hab
    have h' : ϖ * (s a - s b) = 0 := by linear_combination h
    have h'' := (hker _).1 h'
    rw [map_sub, hs, hs, sub_eq_zero] at h''
    exact h''
  · rintro ⟨Q, hQ⟩
    obtain ⟨z, hz⟩ := hgen (Q - Q₁) (by rw [map_sub, hQ, hQ₁, sub_self])
    refine ⟨π z, Subtype.ext ?_⟩
    show Q₁ + ϖ * s (π z) = Q
    have h : ϖ * (s (π z) - z) = 0 := (hker _).2 (by rw [map_sub, hs, sub_self])
    linear_combination h - hz

/-- Comptage : les relèvements (P,Q) de (P₀,Q₀) avec U_n(P,Q) = 0 sont en bijection avec
les relèvements de Q₀ ; il y en a donc |k|. -/
theorem card_lifts {P₀ Q₀ : k} {n : ℕ} (hU : U P₀ Q₀ n = 0) (hd : dU P₀ Q₀ n ≠ 0) :
    Nat.card {x : R × R // π x.1 = P₀ ∧ π x.2 = Q₀ ∧ U x.1 x.2 n = 0} = Nat.card k := by
  rw [← card_fiber π ϖ hsq hker hgen hsurj Q₀]
  apply Nat.card_eq_of_bijective
    (fun x : {x : R × R // π x.1 = P₀ ∧ π x.2 = Q₀ ∧ U x.1 x.2 n = 0} =>
      (⟨x.1.2, x.2.2.1⟩ : {Q : R // π Q = Q₀}))
  constructor
  · rintro ⟨⟨P, Q⟩, hP, hQ, hPU⟩ ⟨⟨P', Q'⟩, hP', hQ', hPU'⟩ h
    have hQQ : Q = Q' := congrArg Subtype.val h
    subst hQQ
    obtain ⟨P₂, -, huniq⟩ := hensel_step π ϖ hsq hker hgen hsurj hU hd hQ
    have hPP : P = P' := (huniq P ⟨hP, hPU⟩).trans (huniq P' ⟨hP', hPU'⟩).symm
    subst hPP
    rfl
  · rintro ⟨Q, hQ⟩
    obtain ⟨P, ⟨hP, hPU⟩, -⟩ := hensel_step π ϖ hsq hker hgen hsurj hU hd hQ
    exact ⟨⟨(P, Q), hP, hQ, hPU⟩, rfl⟩

end Hensel

/-! ## Le théorème 1/p dans ℤ/p² -/

section Principal

variable (p : ℕ) [Fact p.Prime]

/-- Réduction ℤ/p² → ℤ/p. -/
abbrev red : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

omit [Fact p.Prime] in
theorem zsq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  rw [← Nat.cast_mul, ← sq]
  exact ZMod.natCast_self (p ^ 2)

theorem zker (y : ZMod (p ^ 2)) : (p : ZMod (p ^ 2)) * y = 0 ↔ red p y = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, map_natCast, ZMod.natCast_eq_zero_iff, sq]
  exact Nat.mul_dvd_mul_iff_left hp.pos

theorem zgen (y : ZMod (p ^ 2)) (h : red p y = 0) : ∃ z, y = (p : ZMod (p ^ 2)) * z := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨b, rfl⟩ := h
  exact ⟨b, Nat.cast_mul p b⟩

/-- **Théorème 1/p (FA26).** Soit p un premier impair, (P₀,Q₀) une classe modulo p avec
Q₀ ≠ 0 et D₀ = P₀² − 4Q₀ ≠ 0, et τ le rang d'apparition de p. Alors exactement p des p²
couples (P,Q) modulo p² au-dessus de (P₀,Q₀) vérifient U_τ(P,Q) ≡ 0 (mod p²). -/
theorem lucas_wieferich_count (hp2 : p ≠ 2) (P₀ Q₀ : ZMod p) (hQ : Q₀ ≠ 0)
    (hD : P₀ ^ 2 - 4 * Q₀ ≠ 0) (τ : ℕ) (hτ : IsRank P₀ Q₀ τ) :
    Nat.card {x : ZMod (p ^ 2) × ZMod (p ^ 2) //
      red p x.1 = P₀ ∧ red p x.2 = Q₀ ∧ U x.1 x.2 τ = 0} = p := by
  rw [card_lifts (red p) (p : ZMod (p ^ 2)) (zsq p) (zker p) (zgen p)
    (ZMod.castHom_surjective _) hτ.2.1 (dU_ne_zero p hp2 P₀ Q₀ hQ hD τ hτ), Nat.card_zmod]

/-- Le rang d'apparition existe pour toute classe avec Q₀ ≠ 0. -/
theorem rank_exists (P₀ Q₀ : ZMod p) (hQ : Q₀ ≠ 0) : ∃ τ, IsRank P₀ Q₀ τ :=
  exists_rank P₀ Q₀ hQ

/-- Il y a p² relèvements de (P₀,Q₀) modulo p² : la proportion est donc p/p² = 1/p. -/
theorem card_all_lifts (P₀ Q₀ : ZMod p) :
    Nat.card {x : ZMod (p ^ 2) × ZMod (p ^ 2) // red p x.1 = P₀ ∧ red p x.2 = Q₀} = p ^ 2 := by
  have h := card_fiber (red p) (p : ZMod (p ^ 2)) (zsq p) (zker p) (zgen p)
    (ZMod.castHom_surjective _)
  have e : {x : ZMod (p ^ 2) × ZMod (p ^ 2) // red p x.1 = P₀ ∧ red p x.2 = Q₀}
      ≃ {P : ZMod (p ^ 2) // red p P = P₀} × {Q : ZMod (p ^ 2) // red p Q = Q₀} :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, h, h, Nat.card_zmod, sq]

/-- Pont avec les entiers : N | U_n(P,Q) dans ℤ ⇔ U_n(P,Q) = 0 dans ℤ/N. -/
theorem dvd_U_iff (P Q : ℤ) (N n : ℕ) :
    (N : ℤ) ∣ U P Q n ↔ U (P : ZMod N) (Q : ZMod N) n = 0 := by
  have h := map_U (Int.castRingHom (ZMod N)) P Q n
  simp only [eq_intCast] at h
  rw [← h, ZMod.intCast_zmod_eq_zero_iff_dvd]

end Principal

/-! ## Généralisation modulo p^k

Cadre abstrait : `R` anneau fini, `π : R → K` surjection vers un corps, et tout élément
dont la réduction est non nulle est régulier (modèle : R = ℤ/p^(j+1), K = ℤ/p).
Unicité par Taylor ; existence par comptage (une injection d'un ensemble fini dans
lui-même est surjective). -/

section HenselK

variable {R K : Type*} [CommRing R] [Field K] (π : R →+* K)

/-- Racine unique au-dessus de P₀, pour chaque relèvement Q de Q₀. -/
theorem hensel_unique_root [Finite R] (hsurj : Function.Surjective π)
    (hreg : ∀ x, π x ≠ 0 → ∀ h, x * h = 0 → h = 0)
    {P₀ Q₀ : K} {n : ℕ} (hU : U P₀ Q₀ n = 0) (hd : dU P₀ Q₀ n ≠ 0)
    {Q : R} (hQ : π Q = Q₀) : ∃! P : R, π P = P₀ ∧ U P Q n = 0 := by
  obtain ⟨P₁, hP₁⟩ := hsurj P₀
  have key : ∀ a b : R, π a = P₀ → π b = P₀ → U a Q n = U b Q n → a = b := by
    intro a b ha hb hab
    obtain ⟨c, hc⟩ := taylor a (b - a) Q n
    have e1 : a + (b - a) = b := by ring
    rw [e1] at hc
    have h0 : (dU a Q n + (b - a) * c) * (b - a) = 0 := by
      linear_combination (-1 : R) * hc - hab
    have hne : π (dU a Q n + (b - a) * c) ≠ 0 := by
      rw [map_add, map_mul, map_sub, ha, hb, sub_self, zero_mul, add_zero, map_dU, ha, hQ]
      exact hd
    have h1 := hreg _ hne _ h0
    linear_combination (-1 : R) * h1
  have hlift : ∀ h : {h : R // π h = 0}, π (P₁ + h.1) = P₀ := by
    intro h
    rw [map_add, hP₁, h.2, add_zero]
  let g : {h : R // π h = 0} → {h : R // π h = 0} := fun h =>
    ⟨U (P₁ + h.1) Q n, by rw [map_U, hlift h, hQ, hU]⟩
  have ginj : Function.Injective g := by
    intro h h' e
    have e' : U (P₁ + h.1) Q n = U (P₁ + h'.1) Q n := congrArg Subtype.val e
    exact Subtype.ext (add_left_cancel (key _ _ (hlift h) (hlift h') e'))
  obtain ⟨h, hh⟩ := (Finite.injective_iff_surjective.1 ginj) ⟨0, map_zero π⟩
  have hh' : U (P₁ + h.1) Q n = 0 := congrArg Subtype.val hh
  refine ⟨P₁ + h.1, ⟨hlift h, hh'⟩, ?_⟩
  rintro P ⟨hP, hPU⟩
  exact key _ _ hP (hlift h) (hPU.trans hh'.symm)

/-- Si chaque relèvement de Q₀ porte une unique racine, les solutions se comptent comme
les relèvements de Q₀. -/
theorem card_of_unique {P₀ Q₀ : K} {n : ℕ}
    (H : ∀ Q : R, π Q = Q₀ → ∃! P : R, π P = P₀ ∧ U P Q n = 0) :
    Nat.card {x : R × R // π x.1 = P₀ ∧ π x.2 = Q₀ ∧ U x.1 x.2 n = 0}
      = Nat.card {Q : R // π Q = Q₀} := by
  apply Nat.card_eq_of_bijective
    (fun x : {x : R × R // π x.1 = P₀ ∧ π x.2 = Q₀ ∧ U x.1 x.2 n = 0} =>
      (⟨x.1.2, x.2.2.1⟩ : {Q : R // π Q = Q₀}))
  constructor
  · rintro ⟨⟨P, Q⟩, hP, hQ, hPU⟩ ⟨⟨P', Q'⟩, hP', hQ', hPU'⟩ h
    have hQQ : Q = Q' := congrArg Subtype.val h
    subst hQQ
    obtain ⟨P₂, -, huniq⟩ := H Q hQ
    have hPP : P = P' := (huniq P ⟨hP, hPU⟩).trans (huniq P' ⟨hP', hPU'⟩).symm
    subst hPP
    rfl
  · rintro ⟨Q, hQ⟩
    obtain ⟨P, ⟨hP, hPU⟩, -⟩ := H Q hQ
    exact ⟨⟨(P, Q), hP, hQ, hPU⟩, rfl⟩

/-- |R| = |K| · |fibre|, pour chaque fibre de π. -/
theorem card_eq_mul_fiber (hsurj : Function.Surjective π) (a : K) :
    Nat.card R = Nat.card K * Nat.card {y : R // π y = a} := by
  choose s hs using hsurj
  rw [← Nat.card_prod]
  apply Nat.card_eq_of_bijective
    (fun x : R => ((π x, ⟨x - s (π x) + s a, by rw [map_add, map_sub, hs, hs, sub_self, zero_add]⟩) :
      K × {y : R // π y = a}))
  constructor
  · intro x x' e
    have e1 : π x = π x' := congrArg Prod.fst e
    have e2 : x - s (π x) + s a = x' - s (π x') + s a :=
      congrArg (fun t : K × {y : R // π y = a} => t.2.1) e
    rw [e1] at e2
    linear_combination e2
  · rintro ⟨b, y, hy⟩
    have hx : π (y - s a + s b) = b := by rw [map_add, map_sub, hy, hs, hs, sub_self, zero_add]
    refine ⟨y - s a + s b, Prod.ext hx (Subtype.ext ?_)⟩
    show y - s a + s b - s (π (y - s a + s b)) + s a = y
    rw [hx]
    ring

end HenselK

/-! ## Le théorème modulo p^(j+1) : proportion p^(−j) -/

section Puissance

variable (p : ℕ) [Fact p.Prime] (j : ℕ)

/-- Réduction ℤ/p^(j+1) → ℤ/p. -/
abbrev redk : ZMod (p ^ (j + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero j)) (ZMod p)

theorem zreg (x : ZMod (p ^ (j + 1))) (hx : redk p j x ≠ 0) (h : ZMod (p ^ (j + 1)))
    (hxh : x * h = 0) : h = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective h
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hx
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hxh
  rw [ZMod.natCast_eq_zero_iff]
  have hcop : Nat.Coprime (p ^ (j + 1)) a :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hx)
  exact hcop.dvd_of_dvd_mul_left hxh

/-- Chaque classe modulo p a p^j relèvements modulo p^(j+1). -/
theorem card_fiber_pow (a : ZMod p) :
    Nat.card {y : ZMod (p ^ (j + 1)) // redk p j y = a} = p ^ j := by
  have hp : p.Prime := Fact.out
  have h := card_eq_mul_fiber (redk p j) (ZMod.castHom_surjective _) a
  rw [Nat.card_zmod, Nat.card_zmod] at h
  exact Nat.eq_of_mul_eq_mul_left hp.pos (h.symm.trans (pow_succ' p j))

/-- **Théorème modulo p^(j+1) (FA26).** Soit p un premier impair, (P₀,Q₀) une classe
modulo p avec Q₀ ≠ 0 et P₀² − 4Q₀ ≠ 0, et τ le rang d'apparition de p. Alors exactement
p^j des p^(2j) couples (P,Q) modulo p^(j+1) au-dessus de (P₀,Q₀) vérifient
U_τ(P,Q) ≡ 0 (mod p^(j+1)). Proportion : p^(−j), soit p^(−(k−1)) pour k = j + 1. -/
theorem lucas_wieferich_count_pow (hp2 : p ≠ 2) (P₀ Q₀ : ZMod p) (hQ : Q₀ ≠ 0)
    (hD : P₀ ^ 2 - 4 * Q₀ ≠ 0) (τ : ℕ) (hτ : IsRank P₀ Q₀ τ) :
    Nat.card {x : ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) //
      redk p j x.1 = P₀ ∧ redk p j x.2 = Q₀ ∧ U x.1 x.2 τ = 0} = p ^ j := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [card_of_unique (redk p j) (fun Q hQ' =>
    hensel_unique_root (redk p j) (ZMod.castHom_surjective _) (zreg p j) hτ.2.1
      (dU_ne_zero p hp2 P₀ Q₀ hQ hD τ hτ) hQ'), card_fiber_pow]

/-- Il y a p^(2j) relèvements de (P₀,Q₀) modulo p^(j+1). -/
theorem card_all_lifts_pow (P₀ Q₀ : ZMod p) :
    Nat.card {x : ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) //
      redk p j x.1 = P₀ ∧ redk p j x.2 = Q₀} = p ^ (2 * j) := by
  have e : {x : ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) //
        redk p j x.1 = P₀ ∧ redk p j x.2 = Q₀}
      ≃ {P : ZMod (p ^ (j + 1)) // redk p j P = P₀}
        × {Q : ZMod (p ^ (j + 1)) // redk p j Q = Q₀} :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, card_fiber_pow, card_fiber_pow, ← pow_add, two_mul]

end Puissance

end Atlas.LucasWieferich
