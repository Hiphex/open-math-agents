import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R3

/-!
# Prime tests, bilinear sums and the construction of primitive weird numbers

The local prime condition concerns all but a small proportion of centers
near an arbitrary large X. The last step gives prime pairs avoiding all
excess representations at every sufficiently large integer scale.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2
open Filter Finset Real
open scoped Classical

/-- The prime number theorem against short quadratic tests. -/
def H1 : Prop :=
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))
  ∀ (e T ε : ℝ), 0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → ∀ᶠ X : ℕ in atTop,
    ∀ (H u v : ℕ) (b : ℝ), (X:ℝ)^(0.665:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e) →
    X-4*H ≤ u → u ≤ v → v ≤ X+4*H → |b| ≤ T*H/X →
    let f := fun n : ℕ => if n ∈ Ioc u v then
      E ((p:ℝ)/q*((n:ℝ)-X)^2/(2*X)+b*((n:ℝ)-X))/H else 0
    let S := Ioc 0 (X^2)
    ‖(log (X:ℝ):ℂ)*(∑ n ∈ S with n.Prime, f n) - ∑ n ∈ S, f n‖ ≤ ε

/-- Cancellation in products of rough integers against a smooth function
with small correlations with the indicated quadratic waves. -/
def H2 : Prop :=
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))
  ∀ (δ ε : ℝ) (K : ℕ), 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → 0 < ε →
    ∃ (e : ℝ) (T : ℕ), 0 < e ∧ e ≤ 0.001 ∧ 1 ≤ T ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (H : ℕ) (g : ℕ → ℝ) (L : ℝ),
    (X:ℝ)^((2:ℝ)/3-e) ≤ H → (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e/2) →
    let S := Icc (X-3*H) (X+3*H)
    3*H < X → 0 ≤ L → (∀ x, g x ≠ 0 → x ∈ S) → (∀ x, |g x| ≤ 192) →
    (∀ x, |g (x+1)-g x| ≤ L) → L ≤ 10^8*(H:ℝ)/X →
    (∀ q : ℕ, 1 ≤ q → q ≤ T → ∀ p : ℤ, p.natAbs ≤ T →
      ∀ b : ℝ, |b| ≤ T*((3*H:ℕ):ℝ)/X →
      ‖∑ n ∈ S, (g n:ℂ)*(let y := (n:ℝ)-↑(X-3*H); E ((p:ℝ)/(2*q*X)*y^2+b*y))‖ ≤ ((3*H:ℕ):ℝ)/T) →
    let A := ((Icc 1 ⌊(X:ℝ)^(0.64:ℝ)⌋₊).filter
      (fun n => ∀ p : ℕ, p.Prime → p ≤ ⌊(X:ℝ)^δ⌋₊ → ¬p ∣ n)).filter (1 < ·)
    ∀ k < K, log (X:ℝ)*‖∑ v ∈ Fintype.piFinset (fun _ : Fin (k+1) => A),
      (g (∏ i, v i):ℂ)/H‖ ≤ ε

/-- The two estimates give primes in almost all of the required intervals. -/
def H3 : Prop :=
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))
  (∀ (e T ε : ℝ), 0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → ∀ᶠ X : ℕ in atTop,
    ∀ (H u v : ℕ) (b : ℝ), (X:ℝ)^(0.665:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e) →
    X-4*H ≤ u → u ≤ v → v ≤ X+4*H → |b| ≤ T*H/X →
    let f := fun n : ℕ => if n ∈ Ioc u v then
      E ((p:ℝ)/q*((n:ℝ)-X)^2/(2*X)+b*((n:ℝ)-X))/H else 0
    let S := Ioc 0 (X^2)
    ‖(log (X:ℝ):ℂ)*(∑ n ∈ S with n.Prime, f n) - ∑ n ∈ S, f n‖ ≤ ε) →
  (∀ (δ ε : ℝ) (K : ℕ), 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → 0 < ε →
    ∃ (e : ℝ) (T : ℕ), 0 < e ∧ e ≤ 0.001 ∧ 1 ≤ T ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (H : ℕ) (g : ℕ → ℝ) (L : ℝ),
    (X:ℝ)^((2:ℝ)/3-e) ≤ H → (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e/2) →
    let S := Icc (X-3*H) (X+3*H)
    3*H < X → 0 ≤ L → (∀ x, g x ≠ 0 → x ∈ S) → (∀ x, |g x| ≤ 192) →
    (∀ x, |g (x+1)-g x| ≤ L) → L ≤ 10^8*(H:ℝ)/X →
    (∀ q : ℕ, 1 ≤ q → q ≤ T → ∀ p : ℤ, p.natAbs ≤ T →
      ∀ b : ℝ, |b| ≤ T*((3*H:ℕ):ℝ)/X →
      ‖∑ n ∈ S, (g n:ℂ)*(let y := (n:ℝ)-↑(X-3*H); E ((p:ℝ)/(2*q*X)*y^2+b*y))‖ ≤ ((3*H:ℕ):ℝ)/T) →
    let A := ((Icc 1 ⌊(X:ℝ)^(0.64:ℝ)⌋₊).filter
      (fun n => ∀ p : ℕ, p.Prime → p ≤ ⌊(X:ℝ)^δ⌋₊ → ¬p ∣ n)).filter (1 < ·)
    ∀ k < K, log (X:ℝ)*‖∑ v ∈ Fintype.piFinset (fun _ : Fin (k+1) => A),
      (g (∏ i, v i):ℂ)/H‖ ≤ ε) →
  ∃ M, ∀ X : ℕ, M ≤ X → ∃ H A : ℕ, ∃ B : Finset ℕ,
    0 < H ∧ 10000*H ≤ X ∧ X ≤ H*H ∧ 2700*(H*H*H) ≤ X*X ∧
    1000*H*A ≤ X ∧ X < 1000*H*(A+1) ∧ 5000*B.card ≤ H ∧
    ∀ y, X ≤ y+2*H → y ≤ X+2*H → y ∉ B → ∃ p, Nat.Prime p ∧ p ≤ y ∧ y ≤ p+A

/-- The prime intervals yield an arithmetic obstruction for all large scales. -/
def H4 : Prop :=
  (∃ M, ∀ X : ℕ, M ≤ X → ∃ H A : ℕ, ∃ B : Finset ℕ,
    0 < H ∧ 10000*H ≤ X ∧ X ≤ H*H ∧ 2700*(H*H*H) ≤ X*X ∧
    1000*H*A ≤ X ∧ X < 1000*H*(A+1) ∧ 5000*B.card ≤ H ∧
    ∀ y, X ≤ y+2*H → y ≤ X+2*H → y ∉ B → ∃ p, Nat.Prime p ∧ p ≤ y ∧ y ≤ p+A) →
  ∃ Y : ℕ, ∀ M : ℕ, Y ≤ M → ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ M < p ∧ p < q ∧
    M*p*q < (M-1)*(p+1)*(q+1) ∧
    ∀ a b c : ℕ, a < M → (M-1)*(p+1)*(q+1) - M*p*q ≠ a + b*p + c*q

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3.H2 := by
  intro ht hb hv hw
  obtain ⟨Y, hY⟩ := hw (hv ht hb)
  apply OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3.equivalent_to_original.mpr
  intro K
  let k := Y + K
  have hlarge : k+1 < 2^(k+1) := Nat.lt_two_pow_self
  obtain ⟨p,q,hp,hq,hmp,hpq,hab,hmiss⟩ := hY (2^(k+1)) (by unfold k at *; omega)
  refine ⟨k,p,q,by unfold k; omega,hp,hq,hmp,hmp.trans hpq,hpq.ne,hab,?_⟩
  intro b c _ _ pair
  let e := (2^(k+1)-1)*(p+1)*(q+1) - 2^(k+1)*p*q
  apply hmiss (e - (b*p+c*q)) b c
  · unfold e; omega
  · unfold e; omega

end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2
