/-
Atlas des no-go — suites de Lucas : divisibilité, rang d'apparition et loi de Lucas modulo p.

* `U_add` : U_{m+n+1} = U_{m+1} U_{n+1} − Q U_m U_n ; `U_dvd_U_mul`, `U_dvd_U_of_dvd` :
  a | b ⇒ U_a | U_b (dans tout anneau commutatif).
* `rank_dvd` : dans un corps, si Q ≠ 0 et τ est le rang d'apparition, U_n = 0 ⇒ τ | n.
* `U_p_sub_eps` : p impair, p ∤ Q D, e = D^((p−1)/2) = ±1 : U_{p−1} ≡ 0 si e = 1 et
  U_{p+1} ≡ 0 si e = −1 (Frobenius dans 𝔽_p[x]/(x² − P x + Q), sans supposer que c'est un corps).
* `pow_dvd_U_p_sub_eps` : si r_p = v_p(U_τ) ≥ K, alors p^K | U_{p−ε}, ε = (D/p).
Résultats classiques (Lucas 1878). Aucun `sorry`, aucun axiome ajouté.
-/
import AtlasLean.LucasWieferich
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace Atlas.LucasRank

open Atlas.LucasWieferich Polynomial

section Anneau

variable {R : Type*} [CommRing R]

/-- Formule d'addition : U_{m+n+1} = U_{m+1}·U_{n+1} − Q·U_m·U_n. -/
theorem U_add (P Q : R) (m n : ℕ) :
    U P Q (m + n + 1) = U P Q (m + 1) * U P Q (n + 1) - Q * U P Q m * U P Q n := by
  refine two_step (p := fun n => U P Q (m + n + 1) =
    U P Q (m + 1) * U P Q (n + 1) - Q * U P Q m * U P Q n) ?_ ?_ ?_ n
  · simp
  · show U P Q (m + 2) = _
    rw [U_add_two]; simp [U_add_two]; ring
  · intro n h0 h1
    show U P Q (m + n + 2 + 1) = U P Q (m + 1) * U P Q (n + 2 + 1) - Q * U P Q m * U P Q (n + 2)
    have e1 : U P Q (m + n + 2 + 1) = P * U P Q (m + (n + 1) + 1) - Q * U P Q (m + n + 1) := by
      rw [show m + n + 2 + 1 = (m + n + 1) + 2 by ring, U_add_two]; ring_nf
    have e2 : U P Q (n + 2 + 1) = P * U P Q (n + 1 + 1) - Q * U P Q (n + 1) := U_add_two _ _ _
    have e3 : U P Q (n + 2) = P * U P Q (n + 1) - Q * U P Q n := U_add_two _ _ _
    have e4 : U P Q (n + 1 + 1) = P * U P Q (n + 1) - Q * U P Q n := U_add_two _ _ _
    rw [e1, e2, e3, h0, h1, e4]
    ring

/-- Suite de divisibilité : U_a | U_{a j}. -/
theorem U_dvd_U_mul (P Q : R) (a j : ℕ) : U P Q a ∣ U P Q (a * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [show (b + 1) * (j + 1) = (b + 1) * j + b + 1 by ring, U_add]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right ih _ |>.mul_right _)

theorem U_dvd_U_of_dvd (P Q : R) {a b : ℕ} (h : a ∣ b) : U P Q a ∣ U P Q b := by
  obtain ⟨j, rfl⟩ := h; exact U_dvd_U_mul P Q a j

end Anneau

section Corps

variable {k : Type*} [Field k]

/-- Le rang d'apparition divise tout indice d'annulation (Q ≠ 0). -/
theorem rank_dvd (P Q : k) (hQ : Q ≠ 0) {τ : ℕ} (hτ : IsRank P Q τ) :
    ∀ n, U P Q n = 0 → τ ∣ n := by
  obtain ⟨hτ0, hτU, hτmin⟩ := hτ
  have hτ2 : 2 ≤ τ := by
    by_contra h
    have : τ = 1 := by omega
    rw [this] at hτU; simp at hτU
  have hU1 : U P Q (τ - 1) ≠ 0 := hτmin _ (by omega) (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < τ
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact dvd_zero _
      · exact absurd hn (hτmin n hpos hlt)
    · have hsplit := U_add P Q (n - τ) (τ - 1)
      rw [show n - τ + (τ - 1) + 1 = n by omega, show τ - 1 + 1 = τ by omega, hτU, hn,
        mul_zero] at hsplit
      have hs' : Q * U P Q (n - τ) * U P Q (τ - 1) = 0 := by linear_combination hsplit
      have h' : U P Q (n - τ) = 0 := by
        rcases mul_eq_zero.1 hs' with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h hQ
          · exact h
        · exact absurd h hU1
      have := ih (n - τ) (by omega) h'
      have heq : n = (n - τ) + τ := by omega
      rw [heq]; exact dvd_add this dvd_rfl

end Corps


section Frobenius

variable (p : ℕ) [hp : Fact p.Prime]

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) this
  have := hp.out.two_le
  omega

/-- Loi de Lucas modulo p (p impair, p ∤ Q D) : avec e = D^((p−1)/2) = ±1,
U_{p−1} = 0 si e = 1 et U_{p+1} = 0 si e = −1. -/
theorem U_p_sub_eps (hp2 : p ≠ 2) (P Q : ZMod p) (hQ : Q ≠ 0) (hD : P ^ 2 - 4 * Q ≠ 0) :
    ((P ^ 2 - 4 * Q) ^ (p / 2) = 1 → U P Q (p - 1) = 0) ∧
    ((P ^ 2 - 4 * Q) ^ (p / 2) = -1 → U P Q (p + 1) = 0) := by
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
  set β := o P - α with hβ
  have hs : α + β = o P := by rw [hβ]; ring
  have hpr : α * β = o Q := by rw [hβ]; linear_combination (-1 : AdjoinRoot f) * hroot
  have B : ∀ n, (α - β) * o (U P Q n) = α ^ n - β ^ n := by
    intro n
    have := binet α β n
    rw [hs, hpr, ← map_U] at this
    exact this
  set δ := α - β with hδdef
  have hδ : δ ^ 2 = o (P ^ 2 - 4 * Q) := by
    have : o (P ^ 2 - 4 * Q) = (o P) ^ 2 - 4 * o Q := by
      rw [map_sub, map_pow, map_mul, map_ofNat]
    rw [this, ← hs, ← hpr]
    ring
  set e := (P ^ 2 - 4 * Q) ^ (p / 2)
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hp.out.eq_one_or_self_of_dvd 2
    have h2 := Nat.mod_two_eq_zero_or_one p
    rcases h2 with h2 | h2
    · exfalso
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
      rcases this hdvd with h | h <;> omega
    · omega
  have hδp : δ ^ p = δ * o e := by
    have h : δ ^ (2 * (p / 2) + 1) = δ * o e := by
      rw [pow_succ, pow_mul, hδ, ← map_pow, mul_comm]
    rwa [← hodd] at h
  have hfix : ∀ z : ZMod p, (o z) ^ p = o z := fun z => by rw [← map_pow, ZMod.pow_card]
  have h2u : IsUnit (2 : AdjoinRoot f) := by
    have : IsUnit (2 : ZMod p) := (two_ne_zero_zmod p hp2).isUnit
    have h := this.map o
    rwa [map_ofNat] at h
  have h2α : 2 * α = o P + δ := by rw [hδdef, hβ]; ring
  have h2β : 2 * β = o P - δ := by rw [hδdef, hβ]; ring
  have hαp : 2 * α ^ p = o P + δ * o e := by
    have h := congrArg (· ^ p) h2α
    rw [mul_pow, add_pow_char (o P) δ, hfix, hδp] at h
    have h22 : (2 : AdjoinRoot f) ^ p = 2 := by
      have := hfix 2; rwa [map_ofNat] at this
    rwa [h22] at h
  have hβp : 2 * β ^ p = o P - δ * o e := by
    have h := congrArg (· ^ p) h2β
    rw [mul_pow, sub_pow_char (o P) δ, hfix, hδp] at h
    have h22 : (2 : AdjoinRoot f) ^ p = 2 := by
      have := hfix 2; rwa [map_ofNat] at this
    rwa [h22] at h
  have hDo : o (P ^ 2 - 4 * Q) ≠ 0 := fun h => hD (hinj (by rw [h, map_zero]))
  have cancel : ∀ x y : AdjoinRoot f, 2 * x = 2 * y → x = y := fun x y h => h2u.mul_left_cancel h
  have hp1 : p - 1 + 1 = p := by have := hp.out.two_le; omega
  have hpow : ∀ z : AdjoinRoot f, z ^ p = z ^ (p - 1) * z := fun z => by
    rw [← pow_succ, hp1]
  constructor
  · intro he
    rw [he, map_one, mul_one] at hαp hβp
    have hα1 : α ^ p = α := cancel _ _ (by rw [hαp, h2α])
    have hβ1 : β ^ p = β := cancel _ _ (by rw [hβp, h2β])
    have h0 : o (Q * (P ^ 2 - 4 * Q) * U P Q (p - 1)) = 0 := by
      rw [map_mul, map_mul, ← hpr, ← hδ]
      have : δ * o (U P Q (p - 1)) * (α * β) = β * α ^ p - α * β ^ p := by
        rw [hδdef, B, hpow α, hpow β]; ring
      calc α * β * δ ^ 2 * o (U P Q (p - 1)) = δ * (δ * o (U P Q (p - 1)) * (α * β)) := by ring
        _ = 0 := by rw [this, hα1, hβ1]; ring
    have h0' : Q * (P ^ 2 - 4 * Q) * U P Q (p - 1) = 0 := hinj (by rw [h0, map_zero])
    rcases mul_eq_zero.1 h0' with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hQ
      · exact absurd h hD
    · exact h
  · intro he
    rw [he, map_neg, map_one, mul_neg, mul_one] at hαp hβp
    have hα1 : α ^ p = β := cancel _ _ (by rw [hαp, h2β]; ring)
    have hβ1 : β ^ p = α := cancel _ _ (by rw [hβp, h2α]; ring)
    have h0 : o ((P ^ 2 - 4 * Q) * U P Q (p + 1)) = 0 := by
      rw [map_mul, ← hδ]
      have : δ * o (U P Q (p + 1)) = α ^ p * α - β ^ p * β := by
        rw [hδdef, B]; ring
      calc δ ^ 2 * o (U P Q (p + 1)) = δ * (δ * o (U P Q (p + 1))) := by ring
        _ = 0 := by rw [this, hα1, hβ1]; ring
    have h0' : (P ^ 2 - 4 * Q) * U P Q (p + 1) = 0 := hinj (by rw [h0, map_zero])
    rcases mul_eq_zero.1 h0' with h | h
    · exact absurd h hD
    · exact h

end Frobenius

section Entiers

/-- Du rang d'apparition à p − ε : si τ est le rang d'apparition de p sur la ligne (P, Q)
(p impair, p ∤ Q D) et p^K | U_τ, alors p^K | U_{p−1} si e = 1 et p^K | U_{p+1} si e = −1,
où e = D^((p−1)/2) mod p (symbole de Legendre de D). -/
theorem pow_dvd_U_p_sub_eps (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (P Q : ℤ)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hpD : ¬ (p : ℤ) ∣ P ^ 2 - 4 * Q) {K τ : ℕ}
    (hτ : IsRank (P : ZMod p) (Q : ZMod p) τ) (hK : (p : ℤ) ^ K ∣ U P Q τ) :
    ((((P ^ 2 - 4 * Q : ℤ) : ZMod p)) ^ (p / 2) = 1 → (p : ℤ) ^ K ∣ U P Q (p - 1)) ∧
    ((((P ^ 2 - 4 * Q : ℤ) : ZMod p)) ^ (p / 2) = -1 → (p : ℤ) ^ K ∣ U P Q (p + 1)) := by
  have hQ : (Q : ZMod p) ≠ 0 := fun h => hpQ ((ZMod.intCast_zmod_eq_zero_iff_dvd Q p).1 h)
  have hD : ((P : ZMod p)) ^ 2 - 4 * (Q : ZMod p) ≠ 0 := fun h =>
    hpD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; exact h))
  have hcast : (((P ^ 2 - 4 * Q : ℤ) : ZMod p)) = (P : ZMod p) ^ 2 - 4 * (Q : ZMod p) := by
    push_cast; ring
  obtain ⟨h1, h2⟩ := U_p_sub_eps p hp2 (P : ZMod p) (Q : ZMod p) hQ hD
  constructor
  · intro he
    rw [hcast] at he
    have hdvd := rank_dvd _ _ hQ hτ _ (h1 he)
    exact hK.trans (U_dvd_U_of_dvd P Q hdvd)
  · intro he
    rw [hcast] at he
    have hdvd := rank_dvd _ _ hQ hτ _ (h2 he)
    exact hK.trans (U_dvd_U_of_dvd P Q hdvd)

end Entiers

end Atlas.LucasRank
