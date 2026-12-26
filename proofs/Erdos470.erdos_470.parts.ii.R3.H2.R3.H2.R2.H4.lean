import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2

/-!
# Primitive weird numbers with prescribed 2-adic valuation
-/

/- ## Residue -/
section
/-
Finite arithmetic for the primitive weird construction.

The prime distribution problem is separate. The finite
theorem primitive_weird requires two primes in the explicit window below.
All numbers are natural. The phase inequalities encode the open interval
(1/5, 1/4) for the fractional part of w²/X, with j its integer part.
-/

namespace PrimitiveWeird

structure Window (X p q t u w j : Nat) : Prop where
  positive : 0 < X
  left : p + t = X
  right : q = X + u
  lower : u ≤ w
  upper : w ≤ t
  linear : 100 * t ≤ X
  spread : 100 * ((t-u) * t) ≤ X
  cubic : 100 * (t*t*t) ≤ X*X
  phaseLo : 5 * (j*X) + X < 5 * (w*w)
  phaseHi : 4 * (w*w) < 4 * (j*X) + X

def excess (s t u : Nat) : Nat := s + s*(t-u) + t*u

section Arithmetic

variable {X s p q t u w j : Nat}

theorem Window.t_pos (h : Window X p q t u w j) : 0 < t := by
  have h1 := h.phaseLo
  have h2 := h.upper
  by_cases ht : t = 0
  · have : w = 0 := by omega
    simp [this] at h1
  · omega

/-- The error budget for c and for the excess itself. -/
theorem Window.excess_times (h : Window X p q t u w j) (hs : 2*s = X) :
    100 * (excess s t u * t) ≤ 2 * (X*X) := by
  have h1 := Nat.mul_le_mul_left s h.linear
  have h2 := Nat.mul_le_mul_left s h.spread
  have h3 := h.cubic
  have h4 := Nat.mul_le_mul_right t (Nat.mul_le_mul_left t (Nat.le_trans h.lower h.upper))
  have h5 := congrArg (fun z => z*X) hs
  unfold excess
  grind only

theorem Window.excess_small (h : Window X p q t u w j)
    (hs : 2*s = X) {m : Nat} (hm : s+1 = 2*m) :
    excess s t u < m*p := by
  have h1 := h.excess_times hs
  have h2 := Nat.le_mul_of_pos_right (excess s t u) h.t_pos
  have h3 : X ≤ 4*m := by omega
  have h4 : X ≤ 2*p := by
    have := h.linear
    have := h.left
    omega
  have h5 := Nat.mul_le_mul h3 h4
  have h6 := Nat.mul_pos h.positive h.positive
  grind only

theorem Window.coeff (h : Window X p q t u w j)
    (hs : 2*s = X) {c : Nat} (hc : c*q ≤ excess s t u) :
    100 * (c*t) ≤ 2*X := by
  have h1 := h.excess_times hs
  have h2 := Nat.mul_le_mul_right t
    (Nat.le_trans (Nat.mul_le_mul_left c (show X ≤ q by have := h.right; omega)) hc)
  apply Nat.le_of_mul_le_mul_right _ h.positive
  grind only

theorem Window.phase_shift (h : Window X p q t u w j) :
    100 * (j*t) ≤ X := by
  have h1 := h.phaseLo
  have h2 := Nat.mul_le_mul h.upper h.upper
  have h3 := Nat.mul_le_mul_right t (show j*X ≤ t*t by omega)
  have h4 := h.cubic
  apply Nat.le_of_mul_le_mul_right _ h.positive
  grind only

/-- The lower bound is uniform over the entire possible range of c. -/
theorem Window.residue_lo (h : Window X p q t u w j)
    {v c : Nat} (hu : u ≤ v) (hv : v ≤ t) (hc : 100 * (c*t) ≤ 2*X) :
    j*p + 2*(c*v) < t*v := by
  have h1 := h.phaseLo
  have h2 := h.spread
  have h3 := Nat.mul_le_mul_left j (show p ≤ X by have := h.left; omega)
  have h4 := Nat.mul_le_mul_left c hv
  have h5 := Nat.mul_le_mul h.upper (show w ≤ v + (t-u) by have := h.upper; omega)
  grind only

theorem Window.residue_hi (h : Window X p q t u w j) (hs : 2*s = X)
    {v : Nat} (hv : v ≤ t) : s + t*v < (j+1)*p := by
  have h1 := h.phaseHi
  have h2 := h.spread
  have h3 := h.linear
  have h4 := h.phase_shift
  have h5 := h.left
  have ht : t ≤ w + (t-u) := by have := h.lower; omega
  have h6 := Nat.mul_le_mul_left t hv
  have h7 := Nat.mul_le_mul_right t ht
  have h8 := Nat.mul_le_mul_left w ht
  have h9 := Nat.mul_le_mul_left (t-u) h.upper
  have h10 := congrArg (fun z => j*z) h5
  grind only

/-- If t-u=2d and v=u+d then the reduction modulo p is an exact identity. -/
theorem excess_identity {d v : Nat} (hs : 2*s = X) (hp : p+t = X)
    (hd : t-u = 2*d) (hv : v = u+d) :
    excess s t u = s + t*v + d*p := by
  have h1 := congrArg (fun z => d*z) hp
  have h2 := congrArg (fun z => d*z) hs
  unfold excess
  grind only

/-- No nonnegative a,b,c with a ≤ s can represent the excess. -/
theorem no_representation (h : Window X p q t u w j)
    (hs : 2*s = X) (heven : (t-u) % 2 = 0)
    {a b c : Nat} (ha : a ≤ s) (hrep : excess s t u = a + b*p + c*q) : False := by
  let d := (t-u)/2
  let v := u+d
  have hut := Nat.le_trans h.lower h.upper
  have hd : t-u = 2*d := by unfold d; omega
  have hu : u ≤ v := by unfold v; omega
  have hv : v ≤ t := by unfold v; omega
  have hq : q = p + 2*v := by
    have := h.left
    have := h.right
    unfold v
    omega
  have h1 := h.residue_lo hu hv (h.coeff hs (show c*q ≤ excess s t u by omega))
  have h2 := h.residue_hi hs hv
  have h3 := excess_identity hs h.left hd (show v = u+d from rfl)
  have h4 : s + t*v + d*p = a + (b+c)*p + 2*(c*v) := by
    rw [← h3, hrep, hq]
    grind only
  by_cases hbc : b+c ≤ j+d
  · have := Nat.mul_le_mul_right p hbc
    rw [Nat.add_mul j d] at this
    omega
  · have := Nat.mul_le_mul_right p (show (j+1)+d ≤ b+c by omega)
    rw [Nat.add_mul (j+1) d] at this
    omega

end Arithmetic

end PrimitiveWeird
end

section
namespace Erdos470

/-- A prime occurs in the interval [y-A,y]. -/
def NearPrime (A y : ℕ) : Prop := ∃ p, Nat.Prime p ∧ p ≤ y ∧ y ≤ p+A

/-- This is the only analytic hypothesis. The manuscript takes H near
X^(2/3) / (log X)^10000, rounded down, and A near X / (1000 H).
The set B contains the exceptional centers. -/
def LocalPrimes : Prop :=
  ∃ X₀, ∀ X : ℕ, X₀ ≤ X → ∃ H A : ℕ, ∃ B : Finset ℕ,
    0 < H ∧ 10000*H ≤ X ∧ X ≤ H*H ∧ 2700*(H*H*H) ≤ X*X ∧
    1000*H*A ≤ X ∧ X < 1000*H*(A+1) ∧ 5000*B.card ≤ H ∧
    ∀ y, X ≤ y+2*H → y ≤ X+2*H → y ∉ B → NearPrime A y

section Phase

variable {X H A K j : ℕ}

/-- A phase interval contains every integer in a short consecutive run.
No estimates on the distribution of fractional parts are needed. -/
theorem run_of_phase (hh : 0 < H) (hx : 10000*H ≤ X)
    (ha : 1000*H*A ≤ X) (hb : X ≤ H*H)
    (h₁ : H*H ≤ j*X) (h₂ : j*X ≤ 2*(H*H)) :
    ∃ b : ℕ, ∀ i : ℕ, i ≤ A →
      H < b+i ∧ b+i ≤ 2*H ∧
      5*(j*X)+X < 5*((b+i)*(b+i)) ∧ 4*((b+i)*(b+i)) < 4*(j*X)+X := by
  have hxpos : 0 < X := by omega
  have hA : A ≤ H := by
    apply Nat.le_of_mul_le_mul_left _ hh
    linarith
  have hp : 5*(j*X)+X < 5*((2*H)*(2*H)) := by linarith
  have hex : ∃ b : ℕ, 5*(j*X)+X < 5*(b*b) := ⟨2*H, hp⟩
  let b := Nat.find hex
  have hb₀ : 5*(j*X)+X < 5*(b*b) := Nat.find_spec hex
  have hb₁ : H < b := by
    by_contra! h
    have := Nat.mul_self_le_mul_self h
    omega
  have hb₂ : b ≤ 2*H := Nat.find_min' hex hp
  obtain ⟨a, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have hprev : 5*(a*a) ≤ 5*(j*X)+X :=
    Nat.le_of_not_gt (Nat.find_min hex (show a < b by omega))
  refine ⟨b, ?_⟩
  intro i hi
  have hmi := Nat.mul_self_le_mul_self (Nat.le_add_right b i)
  have hgap := Nat.mul_le_mul (show i+1 ≤ A+1 by omega) (show b+i+a ≤ 5*H by omega)
  have h₃ : 4*((b+i)*(b+i)) < 4*(j*X)+X := by
    rw [ht] at hgap ⊢
    linarith
  have h₄ : b+i ≤ 2*H := by
    by_contra! h
    have := Nat.mul_self_le_mul_self h.le
    linarith
  exact ⟨by omega, h₄, by omega, h₃⟩

/-- Different bins of the square phase cannot give the same integer. -/
theorem unique_bin {w j' : ℕ}
    (lo : 5*(j*X)+X < 5*(w*w)) (hi : 4*(w*w) < 4*(j*X)+X)
    (lo' : 5*(j'*X)+X < 5*(w*w)) (hi' : 4*(w*w) < 4*(j'*X)+X) :
    j = j' := by
  rcases lt_trichotomy j j' with h|h|h
  · have := Nat.mul_le_mul_right X (show j+1 ≤ j' by omega)
    linarith
  · exact h
  · have := Nat.mul_le_mul_right X (show j'+1 ≤ j by omega)
    linarith

/-- The number of eligible distances exceeds the number of forbidden
distances. We allow an arbitrary finite set of exceptions. -/
theorem avoid_exceptions (hh : 0 < H) (hx : 10000*H ≤ X)
    (hb : X ≤ H*H) (ha : 1000*H*A ≤ X) (ha' : X < 1000*H*(A+1))
    (D : Finset ℕ) (hs : 2500*D.card ≤ H) :
    ∃ w j : ℕ, w ∉ D ∧ H < w ∧ w ≤ 2*H ∧
      5*(j*X)+X < 5*(w*w) ∧ 4*(w*w) < 4*(j*X)+X := by
  have hx' : 0 < X := by omega
  let K := H*H/X
  have hk : K*X ≤ H*H := Nat.div_mul_le_self _ _
  have hk' : H*H < X*(K+1) := Nat.lt_mul_div_succ _ hx'
  have hp : 0 < K := Nat.div_pos hb hx'
  have hsize : H < 2000*(K*(A+1)) := by
    have hi := Nat.mul_lt_mul_of_pos_left ha' hp
    have := Nat.le_mul_of_pos_left X hp
    apply Nat.lt_of_mul_lt_mul_left (a := H)
    linarith
  let bin (i : ℕ) := K+1+i
  have hr (i : ℕ) : ∃ b : ℕ, ∀ r : ℕ, i < K → r ≤ A →
      H < b+r ∧ b+r ≤ 2*H ∧
      5*(bin i*X)+X < 5*((b+r)*(b+r)) ∧ 4*((b+r)*(b+r)) < 4*(bin i*X)+X := by
    by_cases hi : i < K
    · have h₁ : H*H ≤ bin i*X := by
        have := Nat.mul_le_mul_right X (show K+1 ≤ bin i by unfold bin; omega)
        linarith
      have h₂ : bin i*X ≤ 2*(H*H) := by
        have := Nat.mul_le_mul_right X (show bin i ≤ 2*K by unfold bin; omega)
        linarith
      obtain ⟨b, hc⟩ := run_of_phase hh hx ha hb h₁ h₂
      exact ⟨b, fun r _ => hc r⟩
    · exact ⟨0, fun _ h => False.elim (hi h)⟩
  let b (i : ℕ) := Classical.choose (hr i)
  let f (ir : ℕ × ℕ) := b ir.1 + ir.2
  let S := (Finset.range K) ×ˢ (Finset.range (A+1))
  have valid (x : ℕ × ℕ) (hxS : x ∈ S) :
      H < f x ∧ f x ≤ 2*H ∧
      5*(bin x.1*X)+X < 5*(f x*f x) ∧ 4*(f x*f x) < 4*(bin x.1*X)+X := by
    have h := Finset.mem_product.mp hxS
    exact (Classical.choose_spec (hr x.1)) x.2 (Finset.mem_range.mp h.1)
      (Nat.le_of_lt_succ (Finset.mem_range.mp h.2))
  by_contra! hno
  have hf : Set.MapsTo f ↑S ↑D := by
    intro x hxs
    obtain ⟨a₁, a₂, a₃, a₄⟩ := valid x hxs
    by_contra hb'
    exact hno (f x) (bin x.1) hb' a₁ a₂ a₃ |>.not_gt a₄
  have hinj : Set.InjOn f ↑S := by
    rintro ⟨i,r⟩ h₁ ⟨i',r'⟩ h₂ he
    obtain ⟨_, _, h₃, h₄⟩ := valid _ h₁
    obtain ⟨_, _, h₅, h₆⟩ := valid _ h₂
    rw [he] at h₃ h₄
    have hid := unique_bin h₃ h₄ h₅ h₆
    change K+1+i = K+1+i' at hid
    have hi : i = i' := by omega
    subst i'
    change b i + r = b i + r' at he
    exact Prod.ext rfl (Nat.add_left_cancel he)
  have hc := Finset.card_le_card_of_injOn f hf hinj
  unfold S at hc
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hc
  omega

end Phase

/-- The local prime premise supplies both primes and the phase, for every
sufficiently large center X. -/
theorem LocalPrimes.windows (h : LocalPrimes) :
    ∃ X₀, ∀ X : ℕ, X₀ ≤ X → ∃ p q t u w j,
      Nat.Prime p ∧ Nat.Prime q ∧ 2 < p ∧ 2 < q ∧
      _root_.PrimitiveWeird.Window X p q t u w j := by
  obtain ⟨X₀, h⟩ := h
  refine ⟨X₀, ?_⟩
  intro X hX
  obtain ⟨H, A, B, hh, hx, hb, hc, ha, ha', he, hp⟩ := h X hX
  let Dl := B.image (fun y => X-y)
  let Dr := B.image (fun y => y-X)
  have hsize : 2500*(Dl ∪ Dr).card ≤ H := by
    have hl : Dl.card ≤ B.card := Finset.card_image_le
    have hr : Dr.card ≤ B.card := Finset.card_image_le
    have := Finset.card_union_le Dl Dr
    omega
  obtain ⟨w, j, hw, hw₁, hw₂, hw₃, hw₄⟩ := avoid_exceptions hh hx hb ha ha' _ hsize
  have hL : X-w ∉ B := by
    intro h'
    apply hw
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨X-w, h', by omega⟩)
  have hR : X+w ∉ B := by
    intro h'
    apply hw
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨X+w, h', by omega⟩)
  obtain ⟨p, hpp, hpl, hpr⟩ := hp _ (by omega) (by omega) hL
  obtain ⟨q, hqq, hql, hqr⟩ := hp _ (by omega) (by omega) hR
  let t := X-p
  let u := q-X
  have hA : A ≤ H := by
    apply Nat.le_of_mul_le_mul_left _ hh
    linarith
  have h₁ : t ≤ 3*H := by unfold t; omega
  have h₂ : t-u ≤ 2*A := by unfold t u; omega
  have h₃ : 100*((t-u)*t) ≤ X := by
    have := Nat.mul_le_mul h₂ h₁
    linarith
  have h₄ : 100*(t*t*t) ≤ X*X := by
    have := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₁) h₁
    linarith
  refine ⟨p, q, t, u, w, j, hpp, hqq, by omega, by omega,
    ⟨by omega, ?_, ?_, ?_, ?_, by omega, h₃, h₄, hw₃, hw₄⟩⟩
  all_goals
    simp only [t, u]
    omega

end Erdos470
end

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2.H4 := by
  intro h
  obtain ⟨X₀, hw⟩ := Erdos470.LocalPrimes.windows h
  refine ⟨X₀+3, ?_⟩
  intro M hM
  let s := M-1
  have hs : s+1 = M := by unfold s; omega
  obtain ⟨p,q,t,u,w,j,hp,hq,hp',hq',hwin⟩ := hw (2*s) (by omega)
  have hleft := hwin.left
  have hright := hwin.right
  have hlin := hwin.linear
  have ht := hwin.t_pos
  have hut := hwin.lower.trans hwin.upper
  have hh : (M-1)*(p+1)*(q+1) = M*p*q + PrimitiveWeird.excess s t u := by
    have hu : t-u+u = t := Nat.sub_add_cancel hut
    have h1 := congrArg (fun z => z*(p*q)) hs
    have h2 := congrArg (fun z => z*s) hu
    have h3 := congrArg (fun z => z*s) hleft
    have h4 := congrArg (fun z => z*u) hleft
    change s*(p+1)*(q+1) = _
    unfold PrimitiveWeird.excess
    grind only
  have pos : 0 < PrimitiveWeird.excess s t u := by
    unfold PrimitiveWeird.excess
    omega
  refine ⟨p,q,hp,hq,by omega,by omega,by omega,?_⟩
  intro a b c ha hrep
  have ho := hp.eq_two_or_odd
  have ho' := hq.eq_two_or_odd
  have heven : (t-u)%2 = 0 := by omega
  exact PrimitiveWeird.no_representation hwin rfl heven (a:=a) (b:=b) (c:=c)
    (by omega) (by omega)
