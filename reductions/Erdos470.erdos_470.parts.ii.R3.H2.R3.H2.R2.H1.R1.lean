import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2

/-!
# Reduction of the short prime test to periodic rough cancellation

Estimate harmonic sums over integers with no small prime factor, allowing
a fixed periodic weight and all frequencies in a growing range.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2_H1_R1
open Filter Finset Real
open scoped Classical

/-- Qualitative twisted cancellation on each fixed logarithmic band. -/
def H1 : Prop :=
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))
  ∀ (q : ℕ) (δ a b : ℝ) (ξ : ℕ → ℂ), 0 < q → 0 < δ → δ ≤ a → a < b → b ≤ 0.4 →
    (∀ i, ‖ξ i‖ ≤ 1) → (∀ i j, i % q = j % q → ξ i = ξ j) →
    ∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ u : ℝ,
    t ≤ |u| → |u| ≤ (X:ℝ)^2 →
    let r := fun n : ℕ => if ∀ p : ℕ, p.Prime → p ≤ ⌊(X:ℝ)^δ⌋₊ → ¬p ∣ n then (1:ℝ) else 0
    ‖∑ n ∈ Ioc ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊, (r n:ℂ)*ξ n*E (u*log (n:ℝ))/n‖ ≤ ε

/-- Sieve estimates and transfer to primes. -/
def H2 : Prop :=
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))
  (∀ (q : ℕ) (δ a b : ℝ) (ξ : ℕ → ℂ), 0 < q → 0 < δ → δ ≤ a → a < b → b ≤ 0.4 →
    (∀ i, ‖ξ i‖ ≤ 1) → (∀ i j, i % q = j % q → ξ i = ξ j) →
    ∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ u : ℝ,
    t ≤ |u| → |u| ≤ (X:ℝ)^2 →
    let r := fun n : ℕ => if ∀ p : ℕ, p.Prime → p ≤ ⌊(X:ℝ)^δ⌋₊ → ¬p ∣ n then (1:ℝ) else 0
    ‖∑ n ∈ Ioc ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊, (r n:ℂ)*ξ n*E (u*log (n:ℝ))/n‖ ≤ ε) →
  ∀ (e T ε : ℝ), 0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → ∀ᶠ X : ℕ in atTop,
    ∀ (H u v : ℕ) (b : ℝ), (X:ℝ)^(0.665:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e) →
    X-4*H ≤ u → u ≤ v → v ≤ X+4*H → |b| ≤ T*H/X →
    let f := fun n : ℕ => if n ∈ Ioc u v then
      E ((p:ℝ)/q*((n:ℝ)-X)^2/(2*X)+b*((n:ℝ)-X))/H else 0
    let S := Ioc 0 (X^2)
    ‖(log (X:ℝ):ℂ)*(∑ n ∈ S with n.Prime, f n) - ∑ n ∈ S, f n‖ ≤ ε

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2.H1 := by
  intro h h'
  exact h' h

end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2_H1_R1
