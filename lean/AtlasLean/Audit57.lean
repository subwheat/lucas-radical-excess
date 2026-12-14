import AtlasLean.ProductLemmaFinal

/- Interface arithmétique de la PR 44, indépendante du texte de sa preuve.
   Les trois équations et le rang minimal sont écrits ici explicitement.
   Toute modification de cette spécification doit être relue séparément. -/

namespace Atlas.Audit57

open Atlas.LucasWieferich

theorem initialZero (P Q : ℤ) : U P Q 0 = 0 := rfl
theorem initialOne (P Q : ℤ) : U P Q 1 = 1 := rfl
theorem recurrence (P Q : ℤ) (n : ℕ) :
    U P Q (n + 2) = P * U P Q (n + 1) - Q * U P Q n := rfl

theorem rankMeaning (p : ℕ) (P Q : ZMod p) (t : ℕ) :
    IsRank P Q t ↔
      0 < t ∧ U P Q t = 0 ∧ ∀ n : ℕ, 0 < n → n < t → U P Q n ≠ 0 := Iff.rfl

theorem arithmeticBound (T : Finset (ℤ × ℤ)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) (hk : 1 ≤ k) (X : ℕ) (hX : 2 ≤ X) (hXp : X < p ^ 4) (m : ℕ) (hm : 1 ≤ m)
    (hD : ∀ x ∈ T, x.1 ^ 2 - 4 * x.2 < 0)
    (hPQ : ∀ x ∈ T, IsCoprime x.1 x.2)
    (hQ2 : ∀ x ∈ T, 2 ≤ x.2) (hQX : ∀ x ∈ T, x.2 ≤ (X : ℤ))
    (hpQ : ∀ x ∈ T, ¬ (p : ℤ) ∣ x.2)
    (hpD : ∀ x ∈ T, ¬ (p : ℤ) ∣ x.1 ^ 2 - 4 * x.2)
    (hr : ∀ x ∈ T, ∃ t : ℕ,
      (0 < t ∧ U (x.1 : ZMod p) (x.2 : ZMod p) t = 0 ∧
        ∀ n : ℕ, 0 < n → n < t → U (x.1 : ZMod p) (x.2 : ZMod p) n ≠ 0) ∧
      (p : ℤ) ^ (5 * (k + 1) * 4 ^ k) ∣ U x.1 x.2 t) :
    T.card ^ (k * m) ≤ 2 ^ (k * m) * ((m ^ (m * 2 ^ m)) ^ (2 * k) *
      (2 ^ k * (k ^ k + k.factorial)) ^ m * (6 * 2 ^ (2 ^ k)) ^ (m * k) *
      X ^ (k * (k + 1)) * (p + 1) ^ m) :=
  Atlas.ProductLemmaFinal.lemma_5_7_rank T hp hp2 k hk X hX hXp m hm hD hPQ hQ2 hQX hpQ hpD hr

end Atlas.Audit57
