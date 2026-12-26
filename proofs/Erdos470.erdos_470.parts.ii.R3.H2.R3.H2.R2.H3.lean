import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2

/-!
# Local prime intervals from two analytic estimates
-/

/- ## Cyclic -/
section
/-
# Fourier conventions for the finite prime estimates

The real argument of phase counts turns. The normalized forward transform
has a negative sign and uses counting measure divided by the group order.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Cyclic

def phase (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

private lemma phase_eq (t : ℝ) :
    phase t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ):ℂ)) := by
  unfold phase
  congr 1
  push_cast
  ring

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase_eq, Complex.norm_exp_I_mul_ofReal]

theorem phase_neg (t : ℝ) : phase (-t) = conj (phase t) := by
  rw [phase_eq, phase_eq, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul,
    Complex.ofReal_neg]

theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

theorem norm_phase_sub_one (t : ℝ) : ‖phase t - 1‖ = 2 * |Real.sin (Real.pi*t)| := by
  rw [phase_eq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*Real.pi*t/2 = Real.pi*t by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem le_norm_phase_sub_one {t : ℝ} (ht : |t| ≤ 1/2) :
    4*|t| ≤ ‖phase t-1‖ := by
  have hp := Real.pi_pos
  have h : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos hp]
    nlinarith
  rw [norm_phase_sub_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin h)
    (show (0:ℝ) ≤ 2 by norm_num))
  rw [abs_mul, abs_of_pos hp]
  exact le_of_eq (by field_simp; ring)

variable {N : ℕ} [NeZero N]

theorem stdAddChar_int (N : ℕ) [NeZero N] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod N) = phase ((j:ℝ)/N) := by
  rw [ZMod.stdAddChar_coe, phase]
  push_cast
  rw [mul_div_assoc]

theorem stdAddChar_nat (N : ℕ) [NeZero N] (j : ℕ) :
    ZMod.stdAddChar (j : ZMod N) = phase ((j:ℝ)/N) := by
  simpa using stdAddChar_int N (j:ℤ)

end PrimeReduction.Cyclic
end
end

/- ## UpperSieve -/
section
/-
# A finite upper sieve on an arbitrary interval

For integer cutoff z ≥ 1 and integer interval (x, x+T], write S for the
integers avoiding every prime up to z. Write G for the sum of the reciprocals
of the squarefree integers up to z. The main results are

* `log_le_two_G`, which gives log(z+1) ≤ 2G,
* `sifted_mul_G_sq`, which gives |S| G² ≤ TG + z⁴,
* `sifted_mul_G`, which gives |S| G ≤ T + z⁴/G,
* `sifted_card_le`, which gives |S| ≤ 4T / log(z+1) when z⁴ ≤ T.

The proof uses a finite divisor sum, Möbius inversion and counts of multiples.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section
namespace UpperSieve

/-- The squarefree harmonic sum. -/
def G (z : ℕ) : ℝ := ∑ q ∈ Icc 1 z with Squarefree q, (q : ℝ)⁻¹

/-- The sifted set consists of the integers in (x,x+T] with no prime factor ≤ z. -/
def sifted (x T z : ℕ) : Finset ℕ := by
  classical
  exact (Ioc x (x + T)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ n

theorem mem_sifted {x T z n : ℕ} :
    n ∈ sifted x T z ↔ x < n ∧ n ≤ x + T ∧ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ n := by
  simp only [sifted, mem_filter, mem_Ioc, and_assoc]

theorem one_le_G {z : ℕ} (hz : 1 ≤ z) : 1 ≤ G z := by
  have hh : 1 ∈ (Icc 1 z).filter Squarefree := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  unfold G
  simpa using single_le_sum (f := fun q : ℕ => (q : ℝ)⁻¹)
    (fun a _ => by positivity) hh

/-- Telescoping uses 1/(k+1)² ≤ 1/k - 1/(k+1) for k ≥ 1. -/
private theorem sum_inv_sq (z : ℕ) :
    (∑ b ∈ Icc 1 z, ((b : ℝ)^2)⁻¹) ≤ 2 - (z : ℝ)⁻¹ := by
  induction z with
  | zero => norm_num
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    by_cases hk : k = 0
    · subst k
      norm_num
    have hp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hstep : (((k : ℝ) + 1)^2)⁻¹ ≤ (k : ℝ)⁻¹ - (k + 1 : ℝ)⁻¹ := by
      field_simp
      nlinarith
    linarith

/-- A positive integer is a square times a squarefree number. Its reciprocal
therefore occurs in the product of two finite harmonic sums. -/
theorem log_le_two_G (z : ℕ) : Real.log ((z : ℝ) + 1) ≤ 2 * G z := by
  let Q := (Icc 1 z).filter Squarefree
  let B := Icc 1 z
  let g : ℕ × ℕ → ℕ := fun ab => ab.2^2 * ab.1
  have hsub : Icc 1 z ⊆ (Q ×ˢ B).image g := by
    intro n hn
    obtain ⟨hn1, hnz⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn1
    have ha' : a ∣ n := by rw [← he]; exact dvd_mul_left _ _
    have hb' : b ∣ n := by rw [← he, pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact mem_image.mpr ⟨(a,b), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, (Nat.le_of_dvd hn1 ha').trans hnz⟩, hs⟩,
        mem_Icc.mpr ⟨hb, (Nat.le_of_dvd hn1 hb').trans hnz⟩⟩, he⟩
  have hg0 : 0 ≤ G z := sum_nonneg fun i _ => by positivity
  calc
    Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic z
    _ ≤ ∑ n ∈ (Q ×ˢ B).image g, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ ab ∈ Q ×ˢ B, (g ab : ℝ)⁻¹ :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = G z * ∑ b ∈ B, ((b : ℝ)^2)⁻¹ := by
      simp only [sum_product, G, sum_mul_sum, g, Q, Nat.cast_mul, Nat.cast_pow, mul_inv,
        mul_comm]
    _ ≤ G z * 2 := mul_le_mul_of_nonneg_left
      ((sum_inv_sq z).trans (sub_le_self _ (by positivity))) hg0
    _ = 2 * G z := mul_comm _ _

private theorem G_eq (z : ℕ) :
    G z = ∑ q ∈ Icc 1 z, (μ q : ℝ)^2 / q := by
  rw [G, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : Squarefree q
  · have he : (μ q : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hq
    rw [if_pos hq, he, one_div]
  · simp [hq, moebius_eq_zero_of_not_squarefree hq]

private lemma filter_dvd {q z : ℕ} (hq : q ∈ Icc 1 z) :
    (Icc 1 z).filter (· ∣ q) = q.divisors := by
  obtain ⟨hpos,hz⟩ := mem_Icc.mp hq
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · rintro ⟨hd, hn⟩
    exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,hn⟩),
      (Nat.le_of_dvd hpos hd).trans hz⟩, hd⟩

private lemma mu_sum (m : ℕ) :
    (∑ d ∈ m.divisors, (μ d : ℝ)) = if m = 1 then 1 else 0 := by
  rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  split_ifs <;> simp

/-- The Möbius inversion needed for the coefficients is just
∑_{h | d | q} μ(q/d) = 1_{h=q}. -/
private lemma mu_chain {z q : ℕ} (hq : q ∈ Icc 1 z) (h : ℕ) :
    (∑ d ∈ Icc 1 z with h ∣ d, if d ∣ q then (μ (q / d) : ℝ) else 0) =
      if h = q then 1 else 0 := by
  have hq0 : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
  have hset : ((Icc 1 z).filter fun d => h ∣ d).filter (· ∣ q) =
      q.divisors.filter (fun d => h ∣ d) := by
    rw [← filter_dvd hq]
    ext d
    simp only [mem_filter]
    exact and_right_comm
  rw [← sum_filter, hset]
  by_cases hdiv : h ∣ q
  · rw [sum_filter, ← Nat.sum_div_divisors q
      (fun d => if h ∣ d then (μ (q / d) : ℝ) else 0)]
    calc
      _ = ∑ d ∈ q.divisors, if d ∣ q / h then (μ d : ℝ) else 0 := by
        refine sum_congr rfl fun d hd => ?_
        have hdq := Nat.dvd_of_mem_divisors hd
        simp only [Nat.div_div_self hdq hq0, Nat.dvd_div_iff_mul_dvd hdq,
          Nat.dvd_div_iff_mul_dvd hdiv, Nat.mul_comm d h]
      _ = _ := by
        rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hq0 (Nat.div_dvd_of_dvd hdiv), mu_sum]
        have he : q / h = 1 ↔ h = q := by
          refine ⟨Nat.eq_of_dvd_of_div_eq_one hdiv, ?_⟩
          rintro rfl
          exact Nat.div_self (Nat.pos_of_ne_zero hq0)
        simp only [he]
  · have hne : h ≠ q := fun he => hdiv (he ▸ dvd_refl _)
    rw [if_neg hne]
    refine sum_eq_zero fun d hd => ?_
    exact (hdiv ((mem_filter.mp hd).2.trans
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))).elim

/-- The coefficient of d times the divisibility indicator in the sieve weight. -/
private def coeff (z d : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 z, (μ q : ℝ) / q * (if d ∣ q then (μ (q / d) : ℝ) else 0)

private lemma coeff_one (z : ℕ) : coeff z 1 = G z := by
  rw [coeff, G_eq]
  refine sum_congr rfl fun q _ => ?_
  rw [if_pos (one_dvd q), Nat.div_one]
  ring

private lemma sum_coeff {z h : ℕ} (hh : h ∈ Icc 1 z) :
    (∑ d ∈ Icc 1 z with h ∣ d, coeff z d) = (μ h : ℝ) / h := by
  unfold coeff
  rw [sum_comm]
  calc
    _ = ∑ q ∈ Icc 1 z, if h = q then (μ q : ℝ) / q else 0 := by
      refine sum_congr rfl fun q hq => ?_
      rw [← mul_sum, mu_chain hq, mul_ite, mul_one, mul_zero]
    _ = _ := sum_ite_eq_of_mem _ _ _ hh

private lemma abs_mu (m : ℕ) : |(μ m : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := m))

private lemma abs_coeff (z d : ℕ) : |(d : ℝ) * coeff z d| ≤ z := by
  unfold coeff
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have hbound : ∀ q ∈ Icc 1 z,
      |(d : ℝ) * ((μ q : ℝ) / q * (if d ∣ q then (μ (q / d) : ℝ) else 0))| ≤ 1 := by
    intro q hq
    by_cases hdiv : d ∣ q
    · have hqpos := (mem_Icc.mp hq).1
      have hqr : 0 < (q : ℝ) := by exact_mod_cast hqpos
      have hle : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hqpos hdiv
      rw [if_pos hdiv, abs_mul, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
      have hmu := abs_mu q
      have hmu' := abs_mu (q / d)
      calc
        _ ≤ (q : ℝ) * (1 / (q : ℝ) * 1) := by gcongr
        _ = 1 := by field_simp
    · simp [hdiv]
  simpa [Nat.card_Icc] using sum_le_card_nsmul _ _ 1 hbound

private def A (z n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z with d ∣ n, (d : ℝ) * coeff z d

private lemma A_eq_G {x T z n : ℕ} (hz : 1 ≤ z) (hn : n ∈ sifted x T z) :
    A z n = G z := by
  have hs := (mem_sifted.mp hn).2.2
  unfold A
  rw [sum_eq_single_of_mem 1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hz⟩, one_dvd n⟩)]
  · simp [coeff_one]
  · intro d hd hne
    obtain ⟨hdz,hdn⟩ := mem_filter.mp hd
    obtain ⟨hp,hle⟩ := mem_Icc.mp hdz
    exact (hs d.minFac (Nat.minFac_prime hne) ((Nat.minFac_le hp).trans hle)
      ((Nat.minFac_dvd d).trans hdn)).elim

/-- Decompose gcd(d,e) by grouping all common divisors. -/
private lemma gcd_sum {z d e : ℕ} (hd : d ∈ Icc 1 z) :
    (d.gcd e : ℝ) = ∑ h ∈ Icc 1 z, if h ∣ d ∧ h ∣ e then (h.totient : ℝ) else 0 := by
  obtain ⟨hp,hle⟩ := mem_Icc.mp hd
  have hg : d.gcd e ∈ Icc 1 z := mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_left e hp, (Nat.gcd_le_left e hp).trans hle⟩
  simp only [← Nat.dvd_gcd_iff]
  rw [← sum_filter, filter_dvd hg, ← Nat.cast_sum, Nat.sum_totient]

/-- Diagonalize the main term of the second moment. -/
private lemma main_term (z : ℕ) :
    (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
      coeff z d * coeff z e * (d.gcd e : ℝ)) ≤ G z := by
  calc
    _ = ∑ d ∈ Icc 1 z, ∑ h ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        if h ∣ d ∧ h ∣ e then coeff z d * coeff z e * (h.totient : ℝ) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [gcd_sum hd, mul_sum]
      simp only [mul_ite, mul_zero]
    _ = ∑ h ∈ Icc 1 z, (∑ d ∈ Icc 1 z with h ∣ d, coeff z d)^2 * (h.totient : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [pow_two, sum_filter, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun e _ => ?_
      by_cases hd : h ∣ d <;> by_cases he : h ∣ e <;> simp [hd,he]
    _ ≤ G z := by
      rw [G_eq]
      refine sum_le_sum fun h hh => ?_
      rw [sum_coeff hh]
      have ht : (h.totient : ℝ) ≤ h := by exact_mod_cast Nat.totient_le h
      have hp : 0 < (h : ℝ) := by exact_mod_cast (mem_Icc.mp hh).1
      calc
        _ ≤ ((μ h : ℝ) / h)^2 * h := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
        _ = _ := by field_simp

/-- The discrepancy of the count of multiples on any integer interval is at most one. -/
private lemma count_multiples (x T : ℕ) {m : ℕ} (hm : 0 < m) :
    |(∑ n ∈ Ioc x (x + T), if m ∣ n then (1 : ℝ) else 0) - (T : ℝ) / m| ≤ 1 := by
  have pref (b : ℕ) :
      (∑ n ∈ Ioc 0 b, if m ∣ n then (1 : ℝ) else 0) = ((b / m : ℕ) : ℝ) := by
    rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]
  have split : (∑ n ∈ Ioc x (x + T), if m ∣ n then (1 : ℝ) else 0) =
      (((x + T) / m : ℕ) : ℝ) - ((x / m : ℕ) : ℝ) := by
    have hd : Disjoint (Ioc 0 x) (Ioc x (x + T)) := Ioc_disjoint_Ioc.mpr (by omega)
    rw [← pref, ← pref, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le x) (Nat.le_add_right x T),
      sum_union hd]
    ring
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have lo (b : ℕ) : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / m := by
    rw [le_div_iff₀ hm']
    exact_mod_cast Nat.div_mul_le_self b m
  have hi (b : ℕ) : (b : ℝ) / m ≤ ((b / m : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hm', mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ b hm).le
  have hs : ((↑(x+T : ℕ) : ℝ) / m) = (x : ℝ) / m + (T : ℝ) / m := by
    rw [Nat.cast_add, add_div]
  rw [split, abs_le]
  constructor <;> linarith only [hs, lo x, lo (x + T), hi x, hi (x + T)]

private def term (z d n : ℕ) : ℝ :=
  if d ∣ n then (d : ℝ) * coeff z d else 0

/-- The main term for a pair of divisibility conditions follows from
d e = gcd(d,e) lcm(d,e). The two coefficients cost at most z² in the error. -/
private lemma pair_bound (x T : ℕ) {z d e : ℕ} (hd : d ∈ Icc 1 z) (he : e ∈ Icc 1 z) :
    (∑ n ∈ Ioc x (x + T), term z d n * term z e n) ≤
      T * (coeff z d * coeff z e * (d.gcd e : ℝ)) + (z : ℝ)^2 := by
  let m := d.lcm e
  let w := ((d : ℝ) * coeff z d) * ((e : ℝ) * coeff z e)
  let R := ∑ n ∈ Ioc x (x + T), if m ∣ n then (1 : ℝ) else 0
  have hm : 0 < m := Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have count : (∑ n ∈ Ioc x (x + T), term z d n * term z e n) = w * R := by
    unfold R
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold term m w
    by_cases hd' : d ∣ n <;> by_cases he' : e ∣ n <;>
      simp [Nat.lcm_dvd_iff, hd', he']
  have main : w * ((T : ℝ) / m) = T * (coeff z d * coeff z e * (d.gcd e : ℝ)) := by
    have hde : (d : ℝ) * e = (d.gcd e : ℝ) * m := by
      exact_mod_cast (Nat.gcd_mul_lcm d e).symm
    calc
      _ = ((d : ℝ) * e) * (coeff z d * coeff z e) * ((T : ℝ) / m) := by unfold w; ring
      _ = _ := by rw [hde]; field_simp
  have err : |w * (R - (T : ℝ) / m)| ≤ (z : ℝ)^2 := by
    rw [abs_mul]
    have hw : |w| ≤ (z : ℝ)^2 := by
      unfold w
      rw [abs_mul, pow_two]
      exact mul_le_mul (abs_coeff z d) (abs_coeff z e) (abs_nonneg _) (by positivity)
    exact (mul_le_mul hw (count_multiples x T hm) (abs_nonneg _) (sq_nonneg _)).trans
      (by rw [mul_one])
  rw [mul_sub, main] at err
  rw [count]
  exact sub_le_iff_le_add'.mp (abs_le.mp err).2

private lemma second_moment (x T z : ℕ) :
    (∑ n ∈ Ioc x (x + T), A z n ^ 2) ≤ T * G z + (z : ℝ)^4 := by
  calc
    _ = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, ∑ n ∈ Ioc x (x + T),
        term z d n * term z e n := by
      simp only [A, sum_filter, pow_two, sum_mul_sum, term]
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_comm
    _ ≤ ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        ((T : ℝ) * (coeff z d * coeff z e * (d.gcd e : ℝ)) + (z : ℝ)^2) :=
      sum_le_sum fun d hd => sum_le_sum fun e he => pair_bound x T hd he
    _ = T * (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        coeff z d * coeff z e * (d.gcd e : ℝ)) + (z : ℝ)^4 := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel]
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (main_term z) (by positivity)) _

/-- A finite upper sieve inequality before division by G. -/
theorem sifted_mul_G_sq (x T : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    ((sifted x T z).card : ℝ) * G z ^ 2 ≤ T * G z + (z : ℝ)^4 := by
  calc
    _ = ∑ n ∈ sifted x T z, A z n ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun _ hn => by rw [A_eq_G hz hn]
    _ ≤ ∑ n ∈ Ioc x (x + T), A z n ^ 2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun n hn => mem_Ioc.mpr ⟨(mem_sifted.mp hn).1, (mem_sifted.mp hn).2.1⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ _ := second_moment x T z

/-- A version with the error term divided by the squarefree harmonic sum. -/
theorem sifted_mul_G (x T : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    ((sifted x T z).card : ℝ) * G z ≤ T + (z : ℝ)^4 / G z := by
  have hp : 0 < G z := lt_of_lt_of_le zero_lt_one (one_le_G hz)
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', mul_assoc, ← pow_two]
  exact sifted_mul_G_sq x T hz

/-- If T ≥ z⁴ the sifted set in (x, x+T] has size at most 4T / log(z+1). -/
theorem sifted_card_le (x : ℕ) {T z : ℕ} (hz : 1 ≤ z) (hT : z^4 ≤ T) :
    ((sifted x T z).card : ℝ) ≤ 4 * T / Real.log ((z : ℝ) + 1) := by
  have hG := one_le_G hz
  have hp : 0 < G z := lt_of_lt_of_le zero_lt_one hG
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  have hl : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by linarith)
  have hT' : (z : ℝ)^4 ≤ T := by exact_mod_cast hT
  have herr : (z : ℝ)^4 / G z ≤ T := by
    rw [div_le_iff₀ hp]
    exact hT'.trans (le_mul_of_one_le_right (by positivity) hG)
  rw [le_div_iff₀ hl]
  have hlog := mul_le_mul_of_nonneg_left (log_le_two_G z)
    (Nat.cast_nonneg (α := ℝ) (sifted x T z).card)
  linarith only [sifted_mul_G x T hz, herr, hlog]

/-- The scale used in the local prime argument, with no asymptotic notation. -/
theorem sifted_at_scale (x : ℕ) {T : ℕ} {X : ℝ} (hX : 1 < X)
    (hT : X ^ (1/4 : ℝ) ≤ T) :
    ((sifted x T ⌊X ^ (1/16 : ℝ)⌋₊).card : ℝ) ≤ 64 * T / Real.log X := by
  let z := ⌊X ^ (1/16 : ℝ)⌋₊
  have hx : 0 < X := zero_lt_one.trans hX
  have hz : 1 ≤ z := Nat.floor_pos.mpr (Real.one_le_rpow hX.le (by norm_num))
  have hzT : z^4 ≤ T := by
    have hreal : (z : ℝ)^4 ≤ T := by
      calc
        _ ≤ (X ^ (1/16 : ℝ))^4 := pow_le_pow_left₀ (by positivity)
          (Nat.floor_le (Real.rpow_pos_of_pos hx _).le) 4
        _ = X ^ (1/4 : ℝ) := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
        _ ≤ _ := hT
    exact_mod_cast hreal
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx (1/16 : ℝ))
    (Nat.lt_floor_add_one (X ^ (1/16 : ℝ))).le
  rw [Real.log_rpow hx] at hlog
  have hl : 0 < Real.log ((z : ℝ) + 1) := by
    have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
    exact Real.log_pos (by linarith)
  refine (sifted_card_le x hz hzT).trans ?_
  rw [div_le_div_iff₀ hl (Real.log_pos hX)]
  change 1/16 * Real.log X ≤ Real.log ((z : ℝ) + 1) at hlog
  linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) T)]

/-- In an interval starting at or above the cutoff every prime survives. -/
theorem prime_card_at_scale {x T : ℕ} {X : ℝ} (hX : 1 < X)
    (hx : ⌊X ^ (1/16 : ℝ)⌋₊ ≤ x) (hT : X ^ (1/4 : ℝ) ≤ T) :
    (((Ioc x (x + T)).filter Nat.Prime).card : ℝ) ≤ 64 * T / Real.log X := by
  refine le_trans ?_ (sifted_at_scale x hX hT)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hmem,hprime⟩ := mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hmem
  refine mem_sifted.mpr ⟨hlo,hhi,?_⟩
  intro p hp hpz hd
  have he := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hd
  exact (hpz.trans hx).not_gt (he.symm ▸ hlo)

end UpperSieve
end
end

/- ## Elementary -/
section
open Filter Real Finset PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

def Rough (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ n
open scoped Classical in
def rho (z n : ℕ) : ℝ := if Rough z n then 1 else 0

def divisorSum (R : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 R with d ∣ n, c d

def average (R : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 R, c d / d

end Erdos470.Elementary
end
end

/- ## RoughFactors -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary

variable {a b δ : ℝ} {n m q z X : ℕ}

lemma Rough.of_dvd (h : Rough z n) (hd : m ∣ n) : Rough z m :=
  fun p hp hz hpm => h p hp hz (dvd_trans hpm hd)

lemma Rough.mono (h : Rough z n) (hz : q ≤ z) : Rough q n :=
  fun p hp hm => h p hp (hm.trans hz)

lemma Rough.mul (hn : Rough z n) (hm : Rough z m) : Rough z (n*m) :=
  fun p hp hz hd => (hp.dvd_mul.mp hd).elim (hn p hp hz) (hm p hp hz)

lemma rough_one (z : ℕ) : Rough z 1 :=
  fun _ hp _ => hp.not_dvd_one

lemma rough_prod {α : Type*} {s : Finset α} {f : α → ℕ} (h : ∀ i ∈ s, Rough z (f i)) :
    Rough z (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rough_one z
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun i h' => h i (mem_insert_of_mem h')))

lemma divisors_mul_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p*n).divisors.card ≤ 2*n.divisors.card := by
  let T := n.divisors.image (fun d => p*d)
  have hs : (p*n).divisors ⊆ n.divisors ∪ T := by
    intro d hd
    obtain ⟨h,h0⟩ := Nat.mem_divisors.mp hd
    have hn0 : n ≠ 0 := fun he => h0 (by rw [he,mul_zero])
    obtain ⟨v,hv⟩ := h
    have hh : p ∣ d*v := hv ▸ dvd_mul_right _ _
    rcases hp.dvd_mul.mp hh with h₁|h₁
    · obtain ⟨a,rfl⟩ := h₁
      rw [mul_assoc] at hv
      exact mem_union_right _ (mem_image.mpr ⟨a,Nat.mem_divisors.mpr
        ⟨⟨v,Nat.eq_of_mul_eq_mul_left hp.pos hv⟩,hn0⟩,rfl⟩)
    · obtain ⟨a,rfl⟩ := h₁
      rw [mul_left_comm d] at hv
      exact mem_union_left _ (Nat.mem_divisors.mpr ⟨⟨a,Nat.eq_of_mul_eq_mul_left hp.pos hv⟩,hn0⟩)
  have hT : T.card ≤ n.divisors.card := card_image_le
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

theorem Rough.card_bound (h : Rough z n) (k : ℕ) (hk : n < (z+1)^k) :
    n.divisors.card ≤ 2^k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hk
    rw [show n = 0 by omega]
    simp
  | succ k ih =>
    by_cases h0 : n = 0
    · simp [h0]
    by_cases h1 : n = 1
    · simp only [h1, Nat.divisors_one, card_singleton]
      exact Nat.one_le_pow _ _ (by decide)
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
    have hzp : z+1 ≤ p := by
      by_contra! hlt
      exact h p hp (by omega) hpn
    obtain ⟨m,rfl⟩ := hpn
    have hm : Rough z m := h.of_dvd (dvd_mul_left _ _)
    have hm' : m < (z+1)^k := by
      apply Nat.lt_of_mul_lt_mul_left (a := z+1)
      rw [pow_succ'] at hk
      exact (Nat.mul_le_mul_right _ hzp).trans_lt hk
    rw [pow_succ']
    exact (divisors_mul_prime hp _).trans (Nat.mul_le_mul_left _ (ih hm hm'))

theorem rho_nonneg (z n : ℕ) : 0 ≤ rho z n := by
  unfold rho
  split <;> norm_num

theorem rho_le_one (z n : ℕ) : rho z n ≤ 1 := by
  unfold rho
  split <;> norm_num

theorem rho_mono (h : q ≤ z) (n : ℕ) : rho z n ≤ rho q n := by
  unfold rho
  split
  · rename_i hh
    rw [if_pos (hh.mono h)]
  · split <;> norm_num

theorem rho_sum (x T z : ℕ) :
    (∑ n ∈ Ioc x (x+T), rho z n) = ((UpperSieve.sifted x T z).card:ℝ) := by
  classical
  unfold rho
  rw [← sum_filter (p:=Rough z) (f:=fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem rho_upper (x : ℕ) {T : ℕ} (hq : 1 ≤ q) (hz : q ≤ z) (hT : q^4 ≤ T) :
    (∑ n ∈ Ioc x (x+T), rho z n) ≤ 4*T/log ((q:ℝ)+1) := by
  refine (sum_le_sum (fun i _ => rho_mono hz i)).trans ?_
  rw [rho_sum]
  exact UpperSieve.sifted_card_le x hq hT

end Erdos470.Elementary
end
end

/- ## RoughMass -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary

variable {n d m e z N : ℕ} {L : ℝ}

theorem Rough.coprime (h : Rough z n) (hd : 0 < d) (hz : d ≤ z) :
    n.Coprime d :=
  Nat.coprime_of_dvd fun p hp hpn hpd => h p hp ((Nat.le_of_dvd hd hpd).trans hz) hpn

theorem rough_decomp (h : Rough z n) (h' : Rough z m) (hn : 0 < n) (_hm : 0 < m)
    (hd : 0 < d) (he : 0 < e) (hd' : d ≤ z) (he' : e ≤ z)
    (hh : n*d = m*e) : n = m ∧ d = e := by
  have h₁ : n ∣ m := (h.coprime he he').dvd_of_dvd_mul_right
    (by rw [← hh]; exact dvd_mul_right _ _)
  have h₂ : m ∣ n := (h'.coprime hd hd').dvd_of_dvd_mul_right
    (by rw [hh]; exact dvd_mul_right _ _)
  have heq := Nat.dvd_antisymm h₁ h₂
  subst m
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hn hh⟩

def tilt (L : ℝ) (n : ℕ) := exp (-(log (n:ℝ))/L)
def recip (L : ℝ) (n : ℕ) := tilt L n / n

lemma tilt_pos (L : ℝ) (n : ℕ) : 0 < tilt L n := exp_pos _
lemma recip_nonneg (L : ℝ) (n : ℕ) : 0 ≤ recip L n :=
  div_nonneg (tilt_pos L n).le (by positivity)

lemma tilt_mul (L : ℝ) (hn : 0 < n) (hm : 0 < m) :
    tilt L (n*m) = tilt L n * tilt L m := by
  rw [tilt,tilt,tilt,Nat.cast_mul,log_mul (by positivity) (by positivity),neg_add,add_div,exp_add]

lemma recip_mul (L : ℝ) (n m : ℕ) : recip L (n*m) = recip L n * recip L m := by
  by_cases hn : n = 0
  · simp [recip,hn]
  by_cases hm : m = 0
  · simp [recip,hm]
  rw [recip,recip,recip,tilt_mul L (by omega) (by omega),Nat.cast_mul,div_mul_div_comm]

lemma tilt_drop (hL : 0 < L) (hn : 0 < n) :
    recip L (n+1) ≤ L*(tilt L n - tilt L (n+1)) := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  have hy : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hq := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hq
  have h' : 1/((n+1:ℕ):ℝ) ≤ log ((n+1:ℕ):ℝ) - log (n:ℝ) := by
    have he : 1/((n+1:ℕ):ℝ) + (n:ℝ)/((n+1:ℕ):ℝ) = 1 := by
      rw [← add_div,Nat.cast_succ,add_comm,div_self (by positivity)]
    linarith only [hq,he]
  have ha := (div_le_div_of_nonneg_right h' hL.le).trans
    (by linarith only [add_one_le_exp ((log ((n+1:ℕ):ℝ) - log (n:ℝ))/L)] :
      (log ((n+1:ℕ):ℝ) - log (n:ℝ))/L ≤
        exp ((log ((n+1:ℕ):ℝ) - log (n:ℝ))/L) - 1)
  have he := (div_le_iff₀ hL).mp ha
  have heq : tilt L (n+1) * exp ((log ((n+1:ℕ):ℝ) - log (n:ℝ))/L) = tilt L n := by
    unfold tilt
    rw [← exp_add]
    congr 1
    ring
  unfold recip
  have hg := mul_le_mul_of_nonneg_left he (tilt_pos L (n+1)).le
  rw [← mul_div_assoc,mul_one,← mul_assoc,mul_sub,heq,mul_one,mul_comm _ L] at hg
  exact hg

lemma sum_recip (hL : 0 < L) (N : ℕ) :
    (∑ n ∈ Icc 1 N, recip L n) ≤ 1+L := by
  by_cases hn : N = 0
  · simpa [hn] using (show (0:ℝ) ≤ 1+L by positivity)
  have he : (∑ n ∈ Icc 1 N, recip L n) ≤ 1 + L*(1 - tilt L N) := by
    induction N with
    | zero => contradiction
    | succ n ih =>
      by_cases h : n = 0
      · simp [h,recip,tilt]
      rw [sum_Icc_succ_top (by omega)]
      linarith only [ih h,tilt_drop hL (by omega : 0<n)]
  linarith only [he,mul_pos hL (tilt_pos L N)]

def sift (z N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (Rough z)

@[simp] theorem mem_sift : n ∈ sift z N ↔ 1 ≤ n ∧ n ≤ N ∧ Rough z n := by
  classical
  simp [sift,and_assoc]

theorem rough_inject (hL : 0 < L) (z N : ℕ) :
    (∑ n ∈ sift z N, recip L n) * (∑ d ∈ Icc 1 z, recip L d) ≤ 1+L := by
  let S := (sift z N) ×ˢ (Icc 1 z)
  let f (v : ℕ × ℕ) := v.1*v.2
  have hi : Set.InjOn f ↑S := by
    rintro ⟨n,d⟩ h ⟨m,e⟩ h' heq
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨h₃,h₄⟩ := mem_product.mp h'
    obtain ⟨hn,_,hN⟩ := mem_sift.mp h₁
    obtain ⟨hm,_,hM⟩ := mem_sift.mp h₃
    obtain ⟨hd,hd'⟩ := mem_Icc.mp h₂
    obtain ⟨he,he'⟩ := mem_Icc.mp h₄
    exact Prod.ext_iff.mpr (rough_decomp hN hM hn hm hd he hd' he' heq)
  have hu : S.image f ⊆ Icc 1 (N*z) := by
    intro r hr
    obtain ⟨⟨n,d⟩,h,rfl⟩ := mem_image.mp hr
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨hn,hn',_⟩ := mem_sift.mp h₁
    obtain ⟨hd,hd'⟩ := mem_Icc.mp h₂
    exact mem_Icc.mpr ⟨Nat.mul_pos hn hd,Nat.mul_le_mul hn' hd'⟩
  have he := (sum_le_sum_of_subset_of_nonneg hu
    (fun i _ _ => recip_nonneg L i)).trans (sum_recip hL _)
  rw [sum_image hi,show S = _ from rfl,sum_product] at he
  simpa only [f,recip_mul,← mul_sum,← sum_mul] using he

lemma log_harmonic (z : ℕ) :
    log ((z:ℝ)+1) ≤ ∑ d ∈ Icc 1 z, 1/(d:ℝ) := by
  have h := log_add_one_le_harmonic z
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

lemma recip_lower (hL : 0 < L) (h : log ((z:ℝ)+1) ≤ L) :
    exp (-1) * log ((z:ℝ)+1) ≤ ∑ d ∈ Icc 1 z, recip L d := by
  apply (mul_le_mul_of_nonneg_left (log_harmonic z) (exp_pos _).le).trans
  rw [mul_sum]
  refine sum_le_sum ?_
  intro d hd
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  rw [← mul_div_assoc,mul_one,recip]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [tilt,Real.exp_le_exp,le_div_iff₀ hL]
  have he := (log_le_log (by positivity : (0:ℝ)<d)
    (show (d:ℝ) ≤ (z:ℝ)+1 by exact (Nat.cast_le.mpr hd').trans (by linarith))).trans h
  linarith

theorem rough_mass {z : ℕ} (hz : 1 ≤ log ((z:ℝ)+1)) (N : ℕ) :
    (∑ n ∈ sift z N, recip (log ((z:ℝ)+1)) n) ≤ 2*exp 1 := by
  let L := log ((z:ℝ)+1)
  have hL : 0 < L := zero_lt_one.trans_le hz
  have h := rough_inject hL z N
  have hx := mul_le_mul_of_nonneg_left (recip_lower hL (z:=z) le_rfl)
    (sum_nonneg (s:=sift z N) (fun i _ => recip_nonneg L i))
  apply le_of_mul_le_mul_right _ (mul_pos (exp_pos (-1)) hL)
  apply (hx.trans h).trans
  rw [← mul_assoc, mul_assoc 2,← Real.exp_add]
  simp only [add_neg_cancel, Real.exp_zero, mul_one]
  linarith

end Erdos470.Elementary
end
end

/- ## DirichletLog -/
section
open Filter Real Finset
open scoped ArithmeticFunction
noncomputable section
namespace Erdos470.Elementary
namespace DLog

variable {z n k N : ℕ} {f g : ArithmeticFunction ℝ}

/-- Multiplication of coefficients by log n acts as a derivation on convolution. -/
def deriv (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log n * f n, by simp⟩

@[simp] lemma deriv_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    deriv f n = log n * f n := rfl

lemma deriv_mul (f g : ArithmeticFunction ℝ) :
    deriv (f*g) = deriv f * g + f * deriv g := by
  ext n
  rw [deriv_apply,ArithmeticFunction.add_apply]
  simp only [ArithmeticFunction.mul_apply,deriv_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1,Nat.cast_mul,Real.log_mul
    (by exact_mod_cast h₁) (by exact_mod_cast h₂)]
  ring

lemma deriv_pow (f : ArithmeticFunction ℝ) (k : ℕ) :
    deriv (f^(k+1)) = ((k:ℝ)+1) • (deriv f * f^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1),deriv_mul,ih,smul_mul_assoc,mul_assoc,← pow_succ,mul_comm _ (deriv f)]
    push_cast
    simp only [add_smul,one_smul]

def term (z : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if 1 < n then rho z n else 0,by simp⟩
def main (z : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => rho z n * ArithmeticFunction.vonMangoldt n,by simp⟩

@[simp] lemma term_apply (z n : ℕ) : term z n = if 1 < n then rho z n else 0 := rfl
@[simp] lemma main_apply (z n : ℕ) :
    main z n = rho z n * ArithmeticFunction.vonMangoldt n := rfl

lemma one_add_term (z : ℕ) (hn : n ≠ 0) : (1 + term z) n = rho z n := by
  by_cases h : n = 1
  · simp [h,rho,rough_one]
  · simp [h,show 1 < n by omega]

lemma rho_mul (z a b : ℕ) : rho z (a*b) = rho z a * rho z b := by
  have h : Rough z (a*b) ↔ Rough z a ∧ Rough z b :=
    ⟨fun hx => ⟨hx.of_dvd (dvd_mul_right _ _),hx.of_dvd (dvd_mul_left _ _)⟩,
      fun hx => hx.1.mul hx.2⟩
  classical
  by_cases ha : Rough z a <;> by_cases hb : Rough z b <;> simp [rho,h,ha,hb]

lemma deriv_term (z : ℕ) : deriv (term z) = main z * (1 + term z) := by
  ext n
  have he : deriv (term z) n = rho z n * Real.log n := by
    by_cases h : 1 < n
    · simp [h,mul_comm]
    · interval_cases n <;> simp
  rw [he,← ArithmeticFunction.vonMangoldt_sum, ArithmeticFunction.mul_apply,mul_sum]
  rw [Nat.sum_divisorsAntidiagonal fun a b =>
    main z a * (1 + term z) b]
  refine sum_congr rfl ?_
  intro a ha
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp ha
  have h₁ : n/a ≠ 0 := fun h => hn (by rw [← Nat.mul_div_cancel' hd,h,mul_zero])
  rw [one_add_term z h₁,main_apply]
  conv_lhs => lhs; rw [← Nat.mul_div_cancel' hd, rho_mul]
  ring

def coeff (k : ℕ) := (-1:ℝ)^k / (k+1:ℝ)
def expansion (z k n : ℕ) := ∑ j ∈ range k, coeff j * (term z ^ (j+1)) n

lemma recurrence (z k n : ℕ) :
    log (n:ℝ) * (term z ^ (k+1)) n =
      ((k:ℝ)+1) * ((main z * term z ^ k) n + (main z * term z ^ (k+1)) n) := by
  rw [← deriv_apply,deriv_pow,deriv_term]
  have he : main z * (1 + term z) * term z ^ k =
      main z * term z ^ k + main z * term z ^ (k+1) := by ring
  rw [he,ArithmeticFunction.smul_map,ArithmeticFunction.add_apply,smul_eq_mul]

lemma telescoping (z k n : ℕ) :
    log (n:ℝ) * expansion z k n =
      main z n - (-1:ℝ)^k * (main z * term z ^ k) n := by
  induction k with
  | zero => simp [expansion]
  | succ k ih =>
    rw [expansion,sum_range_succ,mul_add,← expansion,ih,
      mul_left_comm (log _) (coeff k),recurrence,coeff,pow_succ (-1:ℝ) k]
    field_simp
    ring

lemma term_small (h : n < z+1) : term z n = 0 := by
  rw [term_apply]
  split
  · rename_i h1
    have hn : ¬Rough z n := by
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1.ne'
      have hl := Nat.le_of_dvd (by omega : 0 < n) hd
      exact fun ir => ir p hp (by omega) hd
    exact if_neg hn
  · rfl

lemma left_cut (f : ArithmeticFunction ℝ) (h : n < (z+1)^k) :
    (f * term z ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    simp [show n = 0 by omega]
  | succ k ih =>
    rw [pow_succ,← mul_assoc,ArithmeticFunction.mul_apply]
    refine sum_eq_zero ?_
    intro x hx
    by_cases h' : x.2 < z+1
    · rw [term_small h',mul_zero]
    have hh := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hsmall : x.1 < (z+1)^k := by
      by_contra! h1
      rw [pow_succ,← hh] at h
      exact h.not_ge (Nat.mul_le_mul h1 (by omega))
    rw [ih hsmall,zero_mul]

theorem identity (h : n < (z+1)^k) :
    log (n:ℝ) * expansion z k n = rho z n * ArithmeticFunction.vonMangoldt n := by
  rw [telescoping,left_cut _ h,mul_zero,sub_zero,main_apply]

theorem formula (h : n < (z+1)^k) (hn : 1 < n) :
    expansion z k n = rho z n * ArithmeticFunction.vonMangoldt n / log (n:ℝ) := by
  have hp := Real.log_pos (show (1:ℝ)<n by exact_mod_cast hn)
  rw [eq_div_iff hp.ne',mul_comm,identity h]

end DLog
end Erdos470.Elementary
end
end

/- ## OrderedFactors -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace DLog

variable {z n k N : ℕ} {L : ℝ}

def choices (z N : ℕ) := (sift z N).filter (fun i => 1 < i)

@[simp] lemma mem_choices : n ∈ choices z N ↔ 1 < n ∧ n ≤ N ∧ Rough z n := by
  rw [choices,mem_filter,mem_sift]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.le,h.2⟩,h.1⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℕ}

def tapes (z N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Fintype.piFinset fun _ : ι => choices z N

lemma mem_tapes : v ∈ tapes z N ι ↔ ∀ i, v i ∈ choices z N := Fintype.mem_piFinset

lemma tape_pos (h : v ∈ tapes z N ι) : 0 < ∏ i, v i :=
  prod_pos fun i _ => zero_lt_one.trans (mem_choices.mp (mem_tapes.mp h i)).1

lemma tape_rough (h : v ∈ tapes z N ι) : Rough z (∏ i, v i) :=
  rough_prod fun i _ => (mem_choices.mp (mem_tapes.mp h i)).2.2

lemma tape_subset (h : v ∈ tapes z N ι) (he : ∏ i, v i = n) (i : ι) :
    v i ∈ n.divisors := by
  subst n
  exact Nat.mem_divisors.mpr ⟨dvd_prod_of_mem v (mem_univ i),(tape_pos h).ne'⟩

def fiber (S : Finset (ι → ℕ)) (n : ℕ) := S.filter (fun v => ∏ i, v i = n)

lemma fiber_bound {S : Finset (ι → ℕ)} (hs : S ⊆ tapes z N ι) (n : ℕ) :
    (fiber S n).card ≤ n.divisors.card ^ Fintype.card ι := by
  let F := Fintype.piFinset (fun _ : ι => n.divisors)
  have hF : F.card = n.divisors.card ^ Fintype.card ι := by simp [F,Fintype.card_piFinset]
  rw [← hF]
  apply card_le_card
  intro v hv
  obtain ⟨h,he⟩ := mem_filter.mp hv
  exact Fintype.mem_piFinset.mpr (tape_subset (hs h) he)

omit [Fintype ι] in
lemma recip_prod (L : ℝ) (s : Finset ι) (v : ι → ℕ) :
    recip L (∏ i ∈ s, v i) = ∏ i ∈ s, recip L (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [recip,tilt]
  | @insert a s ha ih => rw [prod_insert ha,prod_insert ha,recip_mul,ih]

lemma tape_tilt (hz : 1 ≤ log ((z:ℝ)+1)) (N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (∑ v ∈ tapes z N ι, recip (log ((z:ℝ)+1)) (∏ i, v i)) ≤ (2*exp 1)^Fintype.card ι := by
  unfold tapes
  simp_rw [recip_prod]
  rw [← prod_univ_sum (fun _ : ι => choices z N)
    (fun _ : ι => recip (log ((z:ℝ)+1))),prod_const,card_univ]
  apply pow_le_pow_left₀ (sum_nonneg fun i _ => recip_nonneg _ _) _ _
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ =>
    recip_nonneg _ _)).trans (rough_mass hz N)

lemma tape_mass (hz : 1 ≤ log ((z:ℝ)+1)) {S : Finset (ι → ℕ)}
    (hs : S ⊆ tapes z N ι) {b : ℝ} (hb : ∀ v ∈ S, log ((∏ i, v i:ℕ):ℝ) ≤ b * log ((z:ℝ)+1)) :
    (∑ v ∈ S, 1/((∏ i, v i:ℕ):ℝ)) ≤ exp b * (2*exp 1)^Fintype.card ι := by
  have hL : 0 < log ((z:ℝ)+1) := zero_lt_one.trans_le hz
  have h₁ := (sum_le_sum_of_subset_of_nonneg hs (fun v _ _ =>
    recip_nonneg (log ((z:ℝ)+1)) (∏ i, v i))).trans (tape_tilt hz N ι)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro v hv
  rw [recip,← mul_div_assoc,tilt,← Real.exp_add]
  refine div_le_div_of_nonneg_right (one_le_exp ?_) (by positivity)
  rw [neg_div]
  rw [← sub_eq_add_neg]
  exact sub_nonneg.mpr ((div_le_iff₀ hL).mpr (hb v hv))

def splitFirst (v : Fin (k+1) → ℕ) : ℕ × ℕ := (v 0,∏ i : Fin k, v i.succ)

lemma split_mem {v : Fin (k+1) → ℕ} (h : v ∈ fiber (tapes z N (Fin (k+1))) n) :
    splitFirst v ∈ n.divisorsAntidiagonal := by
  obtain ⟨hv,he⟩ := mem_filter.mp h
  exact Nat.mem_divisorsAntidiagonal.mpr
    ⟨(Fin.prod_univ_succ v).symm.trans he,he ▸ (tape_pos hv).ne'⟩

lemma term_coeff (z : ℕ) (hn : n ≤ N) :
    term z n = if n ∈ choices z N then 1 else 0 := by
  classical
  by_cases h : 1 < n <;> simp [h,rho,hn]

lemma split_fibers {t : ℕ × ℕ} (hN : n ≤ N) (ht : t ∈ n.divisorsAntidiagonal) (k : ℕ) :
    (∑ v ∈ fiber (tapes z N (Fin (k+1))) n with splitFirst v = t, (1:ℝ)) =
      term z t.1 * ((fiber (tapes z N (Fin k)) t.2).card:ℝ) := by
  obtain ⟨a,b⟩ := t
  have h := Nat.mem_divisorsAntidiagonal.mp ht
  change a*b = n ∧ n ≠ 0 at h
  have ha : a ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
    (show a ∣ n from ⟨b,h.1.symm⟩)).trans hN
  change _ = term z a * ((fiber (tapes z N (Fin k)) b).card:ℝ)
  rw [term_coeff z ha]
  split
  · rename_i hc
    rw [one_mul]
    have he : ((fiber (tapes z N (Fin k)) b).card:ℝ) =
        ∑ _ ∈ fiber (tapes z N (Fin k)) b, (1:ℝ) := by simp
    rw [he]
    refine sum_bij' (fun v _ => fun i => v i.succ)
      (fun v _ => Fin.cons (α:=fun _ => ℕ) a v) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_tapes.mpr (fun i =>
        mem_tapes.mp (mem_filter.mp h₁).1 i.succ), congrArg Prod.snd h₂⟩
    · intro v hv
      obtain ⟨hv',he⟩ := mem_filter.mp hv
      have hu : Fin.cons (α:=fun _ => ℕ) a v ∈ tapes z N (Fin (k+1)) := by
        apply mem_tapes.mpr
        intro i
        cases i using Fin.cases with
        | zero => exact hc
        | succ i => simpa using mem_tapes.mp hv' i
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hu,?_⟩,?_⟩
      · rw [Fin.prod_univ_succ]
        simpa [he] using h.1
      · simp [splitFirst,he]
    · intro v hv
      have he : v 0 = a := congrArg Prod.fst (mem_filter.mp hv).2
      rw [← he]
      exact Fin.cons_self_tail v
    · intro v _
      ext i
      simp
  · rename_i hc
    rw [zero_mul]
    apply sum_eq_zero
    intro v hv
    have h₁ := mem_tapes.mp (mem_filter.mp (mem_filter.mp hv).1).1 0
    have he : v 0 = a := congrArg Prod.fst (mem_filter.mp hv).2
    exact (hc (he ▸ h₁)).elim

theorem formula_card (z k : ℕ) (hn : n ≤ N) :
    (term z ^ k) n = ((fiber (tapes z N (Fin k)) n).card:ℝ) := by
  induction k generalizing n with
  | zero =>
    have h : tapes z N (Fin 0) = {(fun _ => 1)} := by
      ext v
      simp [mem_tapes,Subsingleton.elim v (fun _ => 1)]
    by_cases he : n = 1 <;> simp [fiber,h,he,Ne.symm]
  | succ k ih =>
    have he := sum_fiberwise_of_maps_to (s:=fiber (tapes z N (Fin (k+1))) n)
      (g:=splitFirst) (t:=n.divisorsAntidiagonal) (fun _ h => split_mem h)
      (fun _ => (1:ℝ))
    rw [sum_const,nsmul_eq_mul,mul_one] at he
    rw [pow_succ',ArithmeticFunction.mul_apply,← he]
    refine sum_congr rfl ?_
    intro t ht
    have h := Nat.mem_divisorsAntidiagonal.mp ht
    have hd : t.2 ∣ n := h.1 ▸ dvd_mul_left _ _
    rw [split_fibers hn ht k,ih ((Nat.le_of_dvd (by omega) hd).trans hn)]

end DLog
end Erdos470.Elementary
end
end

/- ## SieveTarget -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary

structure Weights (z L R : ℕ) (A : ℝ) (c v : ℕ → ℝ) : Prop where
  upper : ∀ n, rho z n ≤ divisorSum R c n
  error : ∀ n, divisorSum R c n - rho z n ≤ divisorSum R v n
  mass : (∑ d ∈ Icc 1 R, |c d|) ≤ R
  err_mass : (∑ d ∈ Icc 1 R, |v d|) ≤ R
  mean : average R c ≤ 8/log ((z:ℝ)+1)
  err_mean : average R v ≤ 4*exp (-A*L)/log ((z:ℝ)+1)

end Erdos470.Elementary
end
end

/- ## Mertens -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary

lemma factorial_identity (n : ℕ) :
    Real.log (n.factorial:ℝ) =
    ∑ p ∈ n.primesLE, (n.factorial.factorization p:ℝ)*log (p:ℝ) := by
  have h := Nat.prod_factorization_pow_eq_self n.factorial_ne_zero
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  have hp : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩, fun h =>
      ⟨h.2,h.2.dvd_factorial.mpr h.1,n.factorial_ne_zero⟩⟩
  rw [hp] at h
  have h' := congrArg (fun k : ℕ => log (k:ℝ)) h.symm
  simpa only [Nat.cast_prod,Nat.cast_pow, log_prod (fun p hp => pow_ne_zero _
      (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero)),log_pow] using h'

lemma log_factorial_bounds {n : ℕ} (h : 0 < n) :
    (n:ℝ) * log (n:ℝ) - n ≤ log (n.factorial:ℝ) ∧
    log (n.factorial:ℝ) ≤ (n:ℝ) * log (n:ℝ) := by
  have hn := n.factorial_pos
  have h1 := log_le_log (by positivity) (pow_div_factorial_le_exp (n:ℝ) (by positivity) n)
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,log_pow] at h1
  have h2 := log_le_log (by positivity : (0:ℝ)<n.factorial)
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  rw [log_pow] at h2
  exact ⟨by linarith only [h1], h2⟩

lemma prime_factorial_bounds {n p : ℕ} (hp : p.Prime) :
    (n:ℝ)/p ≤ (n.factorial.factorization p:ℝ)+1 ∧
    (n.factorial.factorization p:ℝ) ≤ (n:ℝ)/(p-1:ℝ) := by
  have hp0 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hlu : n/p ≤ (n.factorial.factorization p) := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < (Nat.log p n).succ+1 by omega)]
    simpa using single_le_sum (f := fun i => n / p^i) (s := Ico 1 ((Nat.log p n).succ+1))
      (fun i _ => Nat.zero_le _) (show 1 ∈ Ico 1 ((Nat.log p n).succ+1) from
        mem_Ico.mpr ⟨le_rfl,by omega⟩)
  constructor
  · rw [div_le_iff₀ (by linarith)]
    have h := Nat.lt_mul_div_succ n hp.pos
    rw [mul_comm] at h
    exact_mod_cast (h.le.trans (Nat.mul_le_mul_right p (Nat.succ_le_succ hlu)))
  · rw [le_div_iff₀ (by linarith),mul_comm, ← Nat.cast_one (R:=ℝ),← Nat.cast_sub hp.pos]
    exact_mod_cast (Nat.sub_one_mul_factorization_factorial (n:=n) hp).trans_le (Nat.sub_le _ _)

theorem reciprocal_upper {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ n.primesLE, log (p:ℝ)/p) ≤ log (n:ℝ)+3 := by
  have hn0 : (0:ℝ) < n := by positivity
  have h :
      (n:ℝ)*(∑ p ∈ n.primesLE, log (p:ℝ)/p) ≤ log (n.factorial:ℝ)+Chebyshev.theta n := by
    rw [factorial_identity,Chebyshev.theta_eq_sum_primesLE_log, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hq := (Nat.mem_primesLE.mp hp).2
    have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hq.one_lt.le)
    rw [← add_one_mul,mul_div_left_comm, mul_comm (log (p:ℝ))]
    exact mul_le_mul_of_nonneg_right (prime_factorial_bounds hq).1 hl
  have ht := Chebyshev.theta_le_log4_mul_x hn0.le
  have hl : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  apply le_of_mul_le_mul_left _ hn0
  linarith only [h,ht,(log_factorial_bounds hn).2,mul_le_mul_of_nonneg_right hl hn0.le]

end Erdos470.Elementary
end
end

/- ## Brun -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

abbrev Coeff := Finset ℕ → ℝ

def ev (P : Finset ℕ) (c : Coeff) (x : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, c S * ∏ p ∈ S, x p

def aim (P : Finset ℕ) (x : ℕ → ℝ) : ℝ := ∏ p ∈ P, (1-x p)

def trunc (k : ℕ) (S : Finset ℕ) : ℝ :=
  if S.card ≤ k then (-1:ℝ)^S.card else 0

def slice (k : ℕ) (S : Finset ℕ) : ℝ :=
  if S.card = k then 1 else 0

def reach (P : Finset ℕ) (x : ℕ → ℝ) := ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1

variable {u v : Coeff} {k : ℕ}

lemma aim_nonneg (hx : reach P x) : 0 ≤ aim P x :=
  prod_nonneg (fun p hp => sub_nonneg.mpr (hx p hp).2)

lemma ev_insert (hp : p ∉ P) (u : Coeff) (x : ℕ → ℝ) :
    ev (insert p P) u x = ev P u x + x p * ev P (fun S => u (insert p S)) x := by
  unfold ev
  rw [sum_powerset_insert hp,mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  rw [prod_insert (fun h => hp (mem_powerset.mp hS h))]
  ring

lemma ev_next (hp : p ∉ P) (x : ℕ → ℝ) (k : ℕ) :
    ev (insert p P) (trunc (k+1)) x = ev P (trunc (k+1)) x - x p * ev P (trunc k) x := by
  rw [ev_insert hp, sub_eq_add_neg, ← mul_neg]
  congr 2
  unfold ev
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro S hS
  have hn : p ∉ S := fun h => hp (mem_powerset.mp hS h)
  simp only [trunc,card_insert_of_notMem hn, Nat.add_le_add_iff_right,pow_succ]
  split <;> ring

lemma ev_slice (hp : p ∉ P) (x : ℕ → ℝ) (k : ℕ) :
    ev (insert p P) (slice (k+1)) x = ev P (slice (k+1)) x + x p * ev P (slice k) x := by
  rw [ev_insert hp]
  congr 2
  apply sum_congr rfl
  intro S hS
  have hn : p ∉ S := fun h => hp (mem_powerset.mp hS h)
  simp [slice,card_insert_of_notMem hn]

lemma ev_zero (P : Finset ℕ) (x : ℕ → ℝ) :
    ev P (trunc 0) x = 1 ∧ ev P (slice 0) x = 1 := by
  simp [ev,trunc,slice,ite_mul]

theorem alternating (hx : reach P x) (k : ℕ) :
    0 ≤ (-1:ℝ)^k * (ev P (trunc k) x - aim P x) ∧
    (-1:ℝ)^k * (ev P (trunc k) x - aim P x) ≤ ev P (slice (k+1)) x := by
  induction P using Finset.induction_on generalizing k with
  | empty => simp [ev,aim,trunc,slice]
  | @insert p P hp ih =>
    have h₁ := hx p (mem_insert_self _ _)
    have h₂ : reach P x := fun q hq => hx q (mem_insert_of_mem hq)
    have he : aim (insert p P) x = (1-x p)*aim P x := prod_insert hp
    rw [he,ev_slice hp]
    cases k with
    | zero =>
      have ih0 := ih h₂ 0
      rw [(ev_zero _ _).1,(ev_zero _ _).2,pow_zero,one_mul]
      rw [(ev_zero _ _).1,pow_zero,one_mul] at ih0
      constructor
      · linarith only [ih0.1,mul_nonneg h₁.1 (aim_nonneg h₂)]
      · linarith only [ih0.2,mul_nonneg h₁.1 ih0.1]
    | succ k =>
      rw [ev_next hp]
      obtain ⟨hl,hu⟩ := ih h₂ k
      obtain ⟨hl',hu'⟩ := ih h₂ (k+1)
      have heq : (-1:ℝ)^(k+1) * (ev P (trunc (k+1)) x - x p * ev P (trunc k) x -
          (1-x p)*aim P x) =
          (-1:ℝ)^(k+1)*(ev P (trunc (k+1)) x - aim P x) +
          x p*((-1:ℝ)^k*(ev P (trunc k) x - aim P x)) := by ring
      rw [heq]
      exact ⟨add_nonneg hl' (mul_nonneg h₁.1 hl),
        add_le_add hu' (mul_le_mul_of_nonneg_left hu h₁.1)⟩

structure Bracket (P : Finset ℕ) (u v : Coeff) : Prop where
  encloses : ∀ x, reach P x → aim P x ≤ ev P u x ∧ ev P u x - aim P x ≤ ev P v x

theorem basic (P : Finset ℕ) (L : ℕ) : Bracket P (trunc (2*L)) (slice (2*L+1)) := by
  constructor
  intro x hx
  have h := alternating hx (2*L)
  rw [pow_mul,neg_sq,one_pow,one_pow,one_mul,sub_nonneg] at h
  exact h

lemma disjoint_parts (h : Disjoint P Q) (S : Finset ℕ) :
    Disjoint (S ∩ P) (S ∩ Q) :=
  h.mono (inter_subset_right) (inter_subset_right)

lemma split_parts (hs : S ⊆ P ∪ Q) :
    S ∩ P ∪ S ∩ Q = S := by rw [← inter_union_distrib_left, inter_eq_left.mpr hs]

lemma parts_union (h : Disjoint P Q) (hS : S ⊆ P) (hT : T ⊆ Q) :
    ((S ∪ T) ∩ P,(S ∪ T) ∩ Q) = (S,T) := by
  have h₁ : T ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hT)
  have h₂ : S ∩ Q = ∅ := disjoint_iff_inter_eq_empty.mp (h.mono_left hS)
  rw [union_inter_distrib_right,union_inter_distrib_right,
    inter_eq_left.mpr hS,h₁,h₂,inter_eq_left.mpr hT,union_empty,empty_union]

theorem sum_subsets (h : Disjoint P Q) (f : Finset ℕ → ℝ) :
    ∑ S ∈ (P ∪ Q).powerset, f S =
      ∑ I ∈ P.powerset, ∑ J ∈ Q.powerset, f (I ∪ J) := by
  rw [← sum_product' P.powerset Q.powerset (fun I J => f (I ∪ J))]
  symm
  refine sum_bij (fun ij _ => ij.1 ∪ ij.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨I,J⟩ hij
    simp only [mem_product,mem_powerset] at hij ⊢
    exact union_subset_union hij.1 hij.2
  · rintro ⟨I,J⟩ hij ⟨K,D⟩ hkd he
    simp only [mem_product,mem_powerset] at hij hkd
    change I ∪ J = K ∪ D at he
    rw [← parts_union h hij.1 hij.2,he,parts_union h hkd.1 hkd.2]
  · intro S hS
    exact ⟨(S ∩ P, S ∩ Q),
      mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩,
      split_parts (mem_powerset.mp hS)⟩

def tensor (P Q : Finset ℕ) (u v : Coeff) : Coeff :=
  fun S => u (S ∩ P) * v (S ∩ Q)

lemma tensor_union (h : Disjoint P Q) (hS : S ⊆ P) (hT : T ⊆ Q) (u v : Coeff) :
    tensor P Q u v (S ∪ T) = u S * v T := by
  have h₁ : T ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hT)
  have h₂ : S ∩ Q = ∅ := disjoint_iff_inter_eq_empty.mp (h.mono_left hS)
  rw [tensor,union_inter_distrib_right,union_inter_distrib_right,
    inter_eq_left.mpr hS,h₁,h₂,inter_eq_left.mpr hT,union_empty,empty_union]

lemma ev_tensor (h : Disjoint P Q) (x : ℕ → ℝ) (u v : Coeff) :
    ev (P ∪ Q) (tensor P Q u v) x = ev P u x * ev Q v x := by
  unfold ev
  rw [sum_subsets h, sum_mul]
  apply sum_congr rfl
  intro I hI
  rw [mul_sum]
  apply sum_congr rfl
  intro J hJ
  have hi := mem_powerset.mp hI
  have hj := mem_powerset.mp hJ
  rw [tensor_union h hi hj,prod_union (h.mono hi hj)]
  ring

def defect (P Q : Finset ℕ) (u v u' v' : Coeff) : Coeff :=
  fun S => tensor P Q v u' S + tensor P Q u v' S

lemma ev_defect (h : Disjoint P Q) (x : ℕ → ℝ) (u v u' v' : Coeff) :
    ev (P ∪ Q) (defect P Q u v u' v') x =
      ev P v x * ev Q u' x + ev P u x * ev Q v' x := by
  rw [← ev_tensor h,← ev_tensor h]
  simp only [ev,defect,add_mul,sum_add_distrib]

theorem Bracket.join {u' v' : Coeff} (hu : Bracket P u v) (hv : Bracket Q u' v')
    (h : Disjoint P Q) :
    Bracket (P ∪ Q) (tensor P Q u u') (defect P Q u v u' v') := by
  constructor
  intro y hy
  have hp : reach P y := fun p ht => hy p (mem_union_left _ ht)
  have hq : reach Q y := fun p ht => hy p (mem_union_right _ ht)
  obtain ⟨hu₁,hu₂⟩ := hu.encloses y hp
  obtain ⟨hv₁,hv₂⟩ := hv.encloses y hq
  have ha := aim_nonneg hp
  have hb := aim_nonneg hq
  have h0 := ha.trans hu₁
  have h1 := hb.trans hv₁
  have hf : aim (P ∪ Q) y = aim P y * aim Q y := prod_union h
  rw [hf,ev_tensor h,ev_defect h]
  refine ⟨mul_le_mul hu₁ hv₁ hb h0, ?_⟩
  calc
    _ = (ev P u y - aim P y)*ev Q u' y + aim P y*(ev Q u' y-aim Q y) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hu₂ h1)
      (mul_le_mul hu₁ hv₂ (sub_nonneg.mpr hv₁) h0)

end Brun
end Erdos470.Elementary
end
end

/- ## BrunMean -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

def primeSet (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p
def reci (p : ℕ) : ℝ := 1/p
def mean (P : Finset ℕ) (c : Coeff) : ℝ := ev P c reci
def density (P : Finset ℕ) : ℝ := aim P reci
def level (A : ℝ) (L : ℕ) := exp (-A*L)
def controlled (P : Finset ℕ) : Prop := (∑ p ∈ P, reci p) ≤ 16
def small (P : Finset ℕ) (v : Coeff) (A : ℝ) (L : ℕ) :=
  mean P v ≤ level A L * density P
def highBlock (z : ℕ) := z.primesLE \ z.sqrt.primesLE

lemma primeSet.sub (h : primeSet P) (hq : Q ⊆ P) : primeSet Q := fun p hp => h p (hq hp)

lemma primeSet.reach (h : primeSet P) : reach P reci := by
  intro p hp
  have hx : 1 ≤ (p:ℝ) := by exact_mod_cast (h p hp).one_lt.le
  unfold reci
  exact ⟨by positivity,(div_le_self (by norm_num) hx)⟩

lemma primeSet.nonneg (h : primeSet P) : 0 ≤ density P := aim_nonneg h.reach

lemma density_union (h : Disjoint P Q) : density (P ∪ Q) = density P * density Q := prod_union h

lemma mean_union (h : Disjoint P Q) (u v : Coeff) :
    mean (P ∪ Q) (tensor P Q u v) = mean P u * mean Q v := ev_tensor h _ _ _

lemma high_primes (z : ℕ) : primeSet (highBlock z) :=
  fun _ hp => (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2

lemma controlled_high (hz : 2 ≤ z) : controlled (highBlock z) := by
  have hz0 : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hlog : 1/2 ≤ log (z:ℝ) := by
    apply le_trans _ (log_le_log (by norm_num) hz0)
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have h : log (z:ℝ) * (∑ p ∈ highBlock z, reci p) ≤
      2 * ∑ p ∈ z.primesLE, log (p:ℝ)/p := by
    rw [mul_sum,mul_sum]
    apply le_trans (b := ∑ p ∈ highBlock z, 2*(log (p:ℝ)/p))
    · apply sum_le_sum
      intro p hp
      have hp' := high_primes z p hp
      have hp0 := hp'.pos
      have hgt : z.sqrt < p :=
        lt_of_not_ge (fun hl => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hl,hp'⟩))
      have hpp : (z:ℝ) < (p:ℝ)^2 := by rw [sq]; exact_mod_cast Nat.sqrt_lt.mp hgt
      have hf := log_le_log (by positivity) hpp.le
      rw [log_pow,Nat.cast_ofNat] at hf
      rw [reci, ← mul_div_assoc, mul_one, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hf (by positivity)
    · apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      intro p hp _
      have hl : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
      exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg hl) (by positivity))
  unfold controlled
  apply le_of_mul_le_mul_left _ (by linarith : 0 < log (z:ℝ))
  linarith only [h,hlog,reciprocal_upper (n:=z) (by omega)]

lemma small_log {p : ℕ} (hp : p.Prime) : exp (-2*reci p) ≤ 1-reci p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have h0 : 0 ≤ reci p := by unfold reci; positivity
  have h1 : reci p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
  have h2 : 0 < 1-reci p := by linarith
  rw [← le_log_iff_exp_le h2]
  apply le_trans _ (one_sub_inv_le_log_of_pos h2)
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ h2]
  nlinarith only [h0,h1]

lemma density_lower (hp : primeSet P) (hc : controlled P) : exp (-32) ≤ density P := by
  apply le_trans _ (prod_le_prod (s:=P) (f:=fun p => exp (-2*reci p))
    (fun _ _ => (exp_pos _).le) (fun p h => small_log (hp p h)))
  rw [← exp_sum,← mul_sum, exp_le_exp]
  unfold controlled at hc
  linarith

lemma prod_exponential (hc : controlled P) (A : ℝ) :
    (∏ p ∈ P, (1+exp A * reci p)) ≤ exp (16*exp A) := by
  have h : ∀ p, 0 ≤ exp A * reci p := by intro p; unfold reci; positivity
  refine (prod_le_prod (fun i _ => add_nonneg zero_le_one (h i))
    (fun i _ => (add_comm _ _).trans_le (Real.add_one_le_exp (exp A * reci i)))).trans ?_
  rw [← exp_sum,← mul_sum, exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonneg_right hc (exp_pos _).le

lemma slice_exp (hc : controlled P) (k : ℕ) (A : ℝ) :
    mean P (slice k) ≤ exp (16*exp A - A*k) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (prod_exponential hc A)
  rw [prod_one_add]
  unfold mean ev
  rw [sum_mul]
  apply sum_le_sum
  intro S _
  rw [prod_mul_distrib,prod_const, ← exp_nat_mul]
  by_cases h : S.card = k
  · rw [slice,if_pos h, h, one_mul, mul_comm A]
    exact le_of_eq (mul_comm _ _)
  · rw [slice,if_neg h,zero_mul,zero_mul]
    exact mul_nonneg (exp_pos _).le (prod_nonneg (fun i _ => by unfold reci; positivity))

lemma tight_slice (hp : primeSet P) (hc : controlled P)
    (hA : 1 ≤ A) (hL : 40+16*exp A ≤ L) :
    mean P (slice (2*L+1)) ≤ level A L/8 * density P := by
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have h1 : 8 ≤ exp 8 := by linarith [Real.add_one_le_exp 8]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
  apply (mul_le_mul (slice_exp hc (2*L+1) A) h1 (by norm_num) (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (density_lower hp hc)
    (by unfold level; positivity))
  rw [level,← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith only [hL,hA',mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α:=ℝ) L)]

lemma level_pos (A : ℝ) (L : ℕ) : 0 < level A L := exp_pos _

lemma level_one (hA : 1 ≤ A) (L : ℕ) : level A L ≤ 1 := by
  have ha : 0 ≤ A := zero_le_one.trans hA
  rw [level,exp_le_one_iff,neg_mul]
  exact neg_nonpos.mpr (by positivity)

lemma level_next (hA : 1 ≤ A) (L : ℕ) : level A (L+1) ≤ level A L/2 := by
  rw [level,level,Nat.cast_add,Nat.cast_one,mul_add, mul_one,neg_mul,← sub_eq_add_neg,exp_sub]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (by linarith [add_one_le_exp A])

lemma Bracket.bounds (h : Bracket P u v) (hp : primeSet P) :
    density P ≤ mean P u ∧ mean P u ≤ density P + mean P v ∧ 0 ≤ mean P v := by
  obtain ⟨ha,hb⟩ := h.encloses reci hp.reach
  exact ⟨ha,by unfold mean density; linarith, (sub_nonneg.mpr ha).trans hb⟩

lemma small.join (hp : primeSet P) (hq : primeSet Q) (h : Disjoint P Q)
    (hb : Bracket P u v) (hb' : Bracket Q u₁ v₁)
    (hA : 1 ≤ A) (h₁ : mean P v ≤ level A L/8*density P) (h₂ : small Q v₁ A (L+1)) :
    small (P ∪ Q) (defect P Q u v u₁ v₁) A L := by
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (level_next hA _) hq.nonneg)
  obtain ⟨hp₁,hp₂,hp₃⟩ := hb.bounds hp
  obtain ⟨hq₁,hq₂,hq₃⟩ := hb'.bounds hq
  have ht := level_pos A L
  have hP := hp.nonneg
  have hQ := hq.nonneg
  have h₄ := hp₂.trans (add_le_add le_rfl h₁)
  have h₅ := hq₂.trans (add_le_add le_rfl h₃)
  unfold small
  rw [density_union h,mean,ev_defect h]
  apply (add_le_add (mul_le_mul h₁ h₅ (hQ.trans hq₁) (by positivity))
    (mul_le_mul h₄ h₃ hq₃ (by positivity))).trans
  nlinarith only [mul_le_mul_of_nonneg_right (level_one hA L)
      (by positivity : 0 ≤ level A L*density P*density Q),
    show 0 ≤ level A L*density P*density Q by positivity]

end Brun
end Erdos470.Elementary
end
end

/- ## BrunSpec -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

def rad (S : Finset ℕ) := ∏ p ∈ S, p
def subcoef (u : Coeff) (T : Finset ℕ) : Coeff := fun S => if T ⊆ S then u S else 0
def spec (P : Finset ℕ) (u : Coeff) (T : Finset ℕ) := mean P (subcoef u T)
def base : ℝ := exp 48
def regular (P : Finset ℕ) (u : Coeff) : Prop :=
  ∀ T ⊆ P, |spec P u T| * rad T ≤ base ^ T.card * mean P u

lemma base_ge : 1 ≤ base := one_le_exp (by norm_num)
lemma base_pos : 0 < base := zero_lt_one.trans_le base_ge

lemma rad_pos (hp : primeSet P) : 0 < rad P :=
  prod_pos fun p hp' => (hp p hp').pos

lemma rad_union (h : Disjoint P Q) : rad (P ∪ Q) = rad P * rad Q := prod_union h

lemma prod_reci (T : Finset ℕ) : (∏ p ∈ T, reci p) = 1/(rad T:ℝ) := by
  simp only [reci,rad, prod_div_distrib,prod_const_one,Nat.cast_prod]

lemma spec_empty (P : Finset ℕ) (u : Coeff) : spec P u ∅ = mean P u := by
  simp [spec,mean,ev,subcoef]

lemma spec_tensor (h : Disjoint P Q) (ht : T ⊆ P ∪ Q) (u v : Coeff) :
    spec (P ∪ Q) (tensor P Q u v) T = spec P u (T ∩ P) * spec Q v (T ∩ Q) := by
  unfold spec
  rw [← mean_union h]
  congr 1
  funext S
  have hf : T ⊆ S ↔ T ∩ P ⊆ S ∩ P ∧ T ∩ Q ⊆ S ∩ Q := by
    constructor
    · exact fun hs => ⟨inter_subset_inter hs Subset.rfl, inter_subset_inter hs Subset.rfl⟩
    · rintro ⟨ha,hb⟩
      rw [← split_parts ht]
      exact union_subset (ha.trans inter_subset_left) (hb.trans inter_subset_left)
  simp only [subcoef,tensor,hf]
  split_ifs <;> simp_all

lemma full_spec_bounded (hp : primeSet P) (hu : ∀ S ⊆ P, |u S| ≤ 1) (T : Finset ℕ) :
    |spec P u T| ≤ spec P (fun _ => 1) T := by
  unfold spec mean ev
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro S hS
  have hx : 0 ≤ ∏ p ∈ S, reci p :=
    prod_nonneg fun p hi => (hp.reach _ (mem_powerset.mp hS hi)).1
  rw [abs_mul,abs_of_nonneg hx]
  apply mul_le_mul_of_nonneg_right _ hx
  unfold subcoef
  split
  · exact hu _ (mem_powerset.mp hS)
  · exact le_of_eq abs_zero

lemma spec_self (T : Finset ℕ) :
    spec T (fun _ => 1) T = 1/(rad T:ℝ) := by
  unfold spec mean ev
  rw [sum_eq_single_of_mem T (mem_powerset.mpr Subset.rfl)]
  · simp [subcoef,prod_reci]
  intro S hS hne
  have hn : ¬ T ⊆ S := fun h => hne (Subset.antisymm (mem_powerset.mp hS) h)
  simp [subcoef,hn]

lemma mean_one (hc : controlled P) : mean P (fun _ => 1) ≤ exp 16 := by
  have h := prod_exponential hc 0
  simpa only [exp_zero,one_mul,mul_one,prod_one_add,mean,ev] using h

lemma spec_one (ht : T ⊆ P) :
    spec P (fun _ => 1) T = 1/(rad T:ℝ) * mean (P \ T) (fun _ => 1) := by
  have hd : Disjoint T (P \ T) := disjoint_sdiff_self_right
  have he := spec_tensor hd (show T ⊆ T ∪ (P \ T) from subset_union_left)
    (fun _ => 1) (fun _ => 1)
  rw [union_sdiff_of_subset ht, inter_self, disjoint_iff_inter_eq_empty.mp hd, spec_self,
    spec_empty] at he
  have ht' : tensor T (P \ T) (fun _ => 1) (fun _ => 1) = fun _ => 1 := by
    funext S
    simp [tensor]
  rw [ht'] at he
  exact he

lemma regular_block (hp : primeSet P) (hc : controlled P) (hb : Bracket P u v)
    (hu : ∀ S ⊆ P, |u S| ≤ 1) : regular P u := by
  have hh := (hb.bounds hp).1
  intro T ht
  by_cases he : T = ∅
  · subst T
    simp [spec_empty,abs_of_nonneg (hp.nonneg.trans hh),rad]
  have ht' : controlled (P \ T) :=
    le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => by unfold reci; positivity)) hc
  have hr : (0:ℝ) < rad T := by exact_mod_cast rad_pos (hp.sub ht)
  have h1 : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  calc
    _ ≤ spec P (fun _ => 1) T * rad T :=
      mul_le_mul_of_nonneg_right (full_spec_bounded hp hu _) hr.le
    _ = mean (P \ T) (fun _ => 1) := by rw [spec_one ht]; field_simp
    _ ≤ exp 16 := mean_one ht'
    _ = base * exp (-32) := by rw [base,← exp_add]; norm_num
    _ ≤ _ := mul_le_mul (le_self_pow₀ base_ge h1.ne') ((density_lower hp hc).trans hh)
        (exp_pos _).le (zero_le_one.trans (one_le_pow₀ base_ge))

lemma regular.join (h : Disjoint P Q) (hu : regular P u) (hv : regular Q v)
    (hp : 0 ≤ mean P u) :
    regular (P ∪ Q) (tensor P Q u v) := by
  intro T ht
  have hd := disjoint_parts h T
  have he : rad T = rad (T ∩ P) * rad (T ∩ Q) := by
    rw [← rad_union hd, split_parts ht]
  have hc : T.card = (T ∩ P).card + (T ∩ Q).card := by
    rw [← card_union_of_disjoint hd,split_parts ht]
  rw [spec_tensor h ht,mean_union h,he,hc,Nat.cast_mul,abs_mul,pow_add, mul_mul_mul_comm,
    mul_mul_mul_comm (base^_) (base^_)]
  have hb := base_pos
  exact mul_le_mul (hu _ inter_subset_right) (hv _ inter_subset_right)
    (by positivity) (by positivity)

lemma trunc_bound (N : ℕ) (S : Finset ℕ) : |trunc N S| ≤ 1 := by
  unfold trunc
  split
  · rw [abs_pow]
    simp
  · norm_num

lemma slice_bound (N : ℕ) (S : Finset ℕ) : |slice N S| ≤ 1 := by
  unfold slice
  split <;> norm_num

end Brun
end Erdos470.Elementary
end
end

/- ## BrunBlocks -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

def supported (P : Finset ℕ) (u : Coeff) (M : ℕ) :=
  ∀ S ⊆ P, u S ≠ 0 → rad S ≤ M

structure Pack (P : Finset ℕ) (z L : ℕ) (A : ℝ) (u v : Coeff) : Prop where
  bracket : Bracket P u v
  sizeU : ∀ S ⊆ P, |u S| ≤ 1
  sizeV : ∀ S ⊆ P, |v S| ≤ (z:ℝ)
  supU : supported P u (z^(4*L+6))
  supV : supported P v (z^(4*L+6))
  tiny : small P v A L
  specU : regular P u

lemma primeSet_primesLE (z : ℕ) : primeSet z.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2

lemma supported.join {M N : ℕ} (h : Disjoint P Q)
    (hu : supported P u M) (hv : supported Q v N) :
    supported (P ∪ Q) (tensor P Q u v) (M*N) := by
  intro S hs hn
  have ha : u (S ∩ P) ≠ 0 := fun he => hn (by simp [tensor,he])
  have hb : v (S ∩ Q) ≠ 0 := fun he => hn (by simp [tensor,he])
  have he : rad S = rad (S ∩ P) * rad (S ∩ Q) := by
    rw [← rad_union (disjoint_parts h S),split_parts hs]
  rw [he]
  exact Nat.mul_le_mul (hu _ inter_subset_right ha) (hv _ inter_subset_right hb)

lemma supported.raise {M N : ℕ} (hu : supported P u M) (hm : M ≤ N) :
    supported P u N := fun a h h' => (hu a h h').trans hm

lemma supported.add {M : ℕ} (hu : supported P u M) (hv : supported P v M) :
    supported P (fun S => u S + v S) M := by
  intro S hs hn
  by_cases h : u S = 0
  · exact hv _ hs (fun he => hn (by simp [he,h]))
  · exact hu _ hs h

lemma high_support (hz : 2 ≤ z) (L : ℕ) :
    supported (highBlock z) (trunc (2*L)) (z^(2*L+1)) ∧
    supported (highBlock z) (slice (2*L+1)) (z^(2*L+1)) := by
  have hs (S : Finset ℕ) (h : S ⊆ highBlock z) (hc : S.card ≤ 2*L+1) :
      rad S ≤ z^(2*L+1) := by
    refine (prod_le_pow_card S (fun i => i) z (fun p hp =>
      (Nat.mem_primesLE.mp (mem_sdiff.mp (h hp)).1).1)).trans ?_
    exact Nat.pow_le_pow_right (by omega) hc
  constructor
  · intro S h h'
    apply hs _ h
    unfold trunc at h'
    split at h'
    · omega
    · contradiction
  · intro S h h'
    apply hs _ h
    unfold slice at h'
    split at h' <;> simp_all

lemma support_product (z L : ℕ) :
    z^(2*L+1) * z.sqrt^(4*(L+1)+6) ≤ z^(4*L+6) := by
  rw [show 4*(L+1)+6 = 2*(2*L+5) by omega,pow_mul]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show z.sqrt^2 ≤ z by rw [sq]; exact Nat.sqrt_le z)
    (2*L+5))).trans
  rw [← pow_add,show 2*L+1+(2*L+5) = 4*L+6 by omega]

lemma bound_defect {n : ℕ} (h : n+1 ≤ z)
    (hu : ∀ S ⊆ P, |u S| ≤ 1) (hv : ∀ S ⊆ P, |v S| ≤ 1)
    (hu' : ∀ S ⊆ Q, |u₁ S| ≤ 1) (hv' : ∀ S ⊆ Q, |v₁ S| ≤ (n:ℝ))
    (S : Finset ℕ) : |defect P Q u v u₁ v₁ S| ≤ (z:ℝ) := by
  unfold defect tensor
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul (hv _ inter_subset_right) (hu' _ inter_subset_right)
    (abs_nonneg _) zero_le_one) (mul_le_mul (hu _ inter_subset_right)
    (hv' _ inter_subset_right) (abs_nonneg _) zero_le_one)).trans
  rw [one_mul,one_mul,add_comm]
  exact_mod_cast h

lemma extend_pack (hz : 2 ≤ z) (hA : 1 ≤ A) (hL : 40+16*exp A ≤ L)
    (b : Pack z.sqrt.primesLE z.sqrt (L+1) A u v) :
    ∃ u v, Pack z.primesLE z L A u v := by
  have he : highBlock z ∪ z.sqrt.primesLE = z.primesLE := by
    apply sdiff_union_of_subset
    intro p hp
    obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨ha.trans (Nat.sqrt_le_self _),hb⟩
  have hd : Disjoint (highBlock z) z.sqrt.primesLE := sdiff_disjoint
  have hpr := high_primes z
  have hc := controlled_high hz
  have ht := basic (highBlock z) L
  have hf := regular_block hpr hc ht (fun _ _ => trunc_bound _ _)
  obtain ⟨hs,hv⟩ := high_support hz L
  rw [← he]
  refine ⟨_,_,ht.join b.bracket hd,?_,?_,(hs.join hd b.supU).raise (support_product _ _),
    ((hv.join hd b.supU).add (hs.join hd b.supV)).raise (support_product _ _),
    small.join hpr (primeSet_primesLE _) hd ht b.bracket hA
      (tight_slice hpr hc hA hL) b.tiny, hf.join hd b.specU
      (hpr.nonneg.trans (ht.bounds hpr).1)⟩
  · intro S _
    unfold tensor
    rw [abs_mul]
    exact mul_le_one₀ (trunc_bound _ _) (abs_nonneg _) (b.sizeU _ inter_subset_right)
  · intro S _
    exact bound_defect (Nat.sqrt_lt_self hz)
      (fun _ _ => trunc_bound _ _) (fun _ _ => slice_bound _ _) b.sizeU b.sizeV S

lemma initial_pack (A : ℝ) (L : ℕ) : ∃ u v, Pack (∅ : Finset ℕ) 1 L A u v := by
  have hp : primeSet ∅ := by simp [primeSet]
  have hc : controlled ∅ := by norm_num [controlled]
  refine ⟨_,_,basic ∅ L,(fun _ _ => trunc_bound _ _),?_,?_,?_,?_,
    regular_block hp hc (basic ∅ L) (fun _ _ => trunc_bound _ _)⟩
  · intro S _
    simpa only [Nat.cast_one] using slice_bound (2*L+1) S
  · intro S h _
    simp [show S = ∅ by simpa using h,rad]
  · intro S h _
    simp [show S = ∅ by simpa using h,rad]
  · simpa [small,mean,density,aim,ev,slice] using (level_pos A L).le

theorem pack (hz : 1 ≤ z) (hA : 1 ≤ A) (hL : 40+16*exp A ≤ L) :
    ∃ u v, Pack z.primesLE z L A u v := by
  induction z using Nat.strong_induction_on generalizing L with
  | h z ih =>
    by_cases hz' : z = 1
    · subst z
      have he : Nat.primesLE 1 = ∅ := by
        ext p
        simp only [Nat.mem_primesLE,notMem_empty,iff_false]
        exact fun h => (not_lt.mpr h.1) h.2.one_lt
      rw [he]
      exact initial_pack A L
    have h2 : 2 ≤ z := by omega
    have hs : 1 ≤ z.sqrt := Nat.le_sqrt.mpr (by omega)
    obtain ⟨u,v,b⟩ := ih z.sqrt (Nat.sqrt_lt_self h2) hs
      (L:=L+1) (by push_cast; linarith)
    exact extend_pack h2 hA hL b

end Brun
end Erdos470.Elementary
end
end

/- ## BrunExpansion -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

variable {M R n d q : ℕ}

def codes (P : Finset ℕ) := P.powerset.image rad

def encode (P : Finset ℕ) (u : Coeff) (d : ℕ) : ℝ :=
  if d ∈ codes P then u d.primeFactors else 0

lemma factors (hp : primeSet P) : (rad P).primeFactors = P := Nat.primeFactors_prod hp

lemma squarefree (hp : primeSet P) : Squarefree (rad P) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i hi j hj hij => ?_)
    fun i hi => (hp i hi).squarefree
  change IsRelPrime i j
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hp _ hi) (hp _ hj)).mpr hij

lemma rad_dvd (ht : T ⊆ P) : rad T ∣ rad P := prod_dvd_prod_of_subset _ _ _ ht

lemma code_iff (hp : primeSet P) : d ∈ codes P ↔ d ∣ rad P := by
  constructor
  · intro h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    exact rad_dvd (mem_powerset.mp hS)
  · intro hd
    have hsf := (squarefree hp).squarefree_of_dvd hd
    have he : rad d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hsf
    have ht := Nat.primeFactors_mono hd (rad_pos hp).ne'
    rw [factors hp] at ht
    exact mem_image.mpr ⟨_,mem_powerset.mpr ht,he⟩

lemma encode_rad (hp : primeSet P) (hs : S ⊆ P) :
    encode P u (rad S) = u S := by
  rw [encode,if_pos ((code_iff hp).mpr (rad_dvd hs)), factors (hp.sub hs)]

lemma encode_support (hp : primeSet P) (hs : supported P u M) (hd : encode P u d ≠ 0) :
    d ∈ Icc 1 M ∧ d ∈ codes P := by
  have h : d ∈ codes P := by
    by_contra he
    exact hd (if_neg he)
  rcases mem_image.mp h with ⟨S,hS,rfl⟩
  have ht := mem_powerset.mp hS
  rw [encode_rad hp ht] at hd
  exact ⟨mem_Icc.mpr ⟨rad_pos (hp.sub ht),hs _ ht hd⟩,h⟩

lemma encode_twist (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R)
    (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 R, encode P u d * f d) = ∑ S ∈ P.powerset, u S * f (rad S) := by
  have hi : Set.InjOn rad ↑P.powerset := by
    intro S h T h' he
    simpa only [factors (hp.sub (mem_powerset.mp h)),
      factors (hp.sub (mem_powerset.mp h'))] using congrArg Nat.primeFactors he
  have hc : (∑ d ∈ Icc 1 R, encode P u d * f d) = ∑ d ∈ codes P, encode P u d * f d := by
    apply sum_congr_of_eq_on_inter
    · intro d hd hn
      rw [encode,if_neg hn,zero_mul]
    · intro d hd hn
      by_cases h : encode P u d = 0
      · rw [h,zero_mul]
      · have hd' := mem_Icc.mp (encode_support hp hs h).1
        exact (hn (mem_Icc.mpr ⟨hd'.1,hd'.2.trans hm⟩)).elim
    · intros; rfl
  rw [hc,codes,sum_image hi]
  exact sum_congr rfl fun S hS => by rw [encode_rad hp (mem_powerset.mp hS)]

lemma encode_mass (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R)
    (hC : 0 ≤ C) (hu : ∀ S ⊆ P, |u S| ≤ C) :
    ∑ d ∈ Icc 1 R, |encode P u d| ≤ M*C := by
  have he : ∑ d ∈ Icc 1 R, |encode P u d| = ∑ d ∈ Icc 1 M, |encode P u d| := by
    symm
    refine sum_subset (Icc_subset_Icc_right hm) ?_
    intro d _ hd
    rw [abs_eq_zero]
    exact by_contra fun h => hd (encode_support hp hs h).1
  rw [he]
  apply le_trans (b:=∑ _ ∈ Icc 1 M, C)
  · apply sum_le_sum
    intro d _
    by_cases h : d ∈ codes P
    · obtain ⟨S,hS,rfl⟩ := mem_image.mp h
      rw [encode_rad hp (mem_powerset.mp hS)]
      exact hu _ (mem_powerset.mp hS)
    · rw [encode,if_neg h,abs_zero]
      exact hC
  · simp

def flag (n p : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma flag_reach (P : Finset ℕ) (n : ℕ) : reach P (flag n) := by
  intro p _
  unfold flag
  split <;> norm_num

lemma prod_flag (hp : primeSet P) (n : ℕ) :
    ∏ p ∈ P, flag n p = if rad P ∣ n then (1:ℝ) else 0 := by
  by_cases h : rad P ∣ n
  · rw [if_pos h]
    exact prod_eq_one (fun p hs => if_pos (dvd_trans (dvd_prod_of_mem (fun q => q) hs) h))
  · rw [if_neg h]
    have hu : ¬∀ p ∈ P, p ∣ n :=
      fun ha => h (Finset.prod_primes_dvd _ (fun p hs => (hp p hs).prime) ha)
    push Not at hu
    obtain ⟨p,hs,hn⟩ := hu
    exact prod_eq_zero hs (if_neg hn)

lemma aim_flag (z n : ℕ) : aim z.primesLE (flag n) = rho z n := by
  unfold rho
  split
  · rename_i h
    apply prod_eq_one
    intro p hp
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp hp
    rw [flag,if_neg (h p hp' hl),sub_zero]
  · rename_i h
    unfold Rough at h
    push Not at h
    obtain ⟨p,hp,hl,hpn⟩ := h
    exact prod_eq_zero (Nat.mem_primesLE.mpr ⟨hl,hp⟩) (by rw [flag,if_pos hpn,sub_self])

lemma encode_value (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R) (n : ℕ) :
    divisorSum R (encode P u) n = ev P u (flag n) := by
  have he := encode_twist hp hs hm (flag n)
  refine Eq.trans ?_ (he.trans ?_)
  · simp [divisorSum,sum_filter,flag,mul_ite]
  · exact sum_congr rfl (fun S hS => by rw [prod_flag (hp.sub (mem_powerset.mp hS))]; rfl)

lemma encode_mean (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R) :
    average R (encode P u) = mean P u := by
  have he := encode_twist hp hs hm reci
  simp only [mean,ev,prod_reci]
  simpa only [average,reci,← mul_div_assoc,mul_one] using he

end Brun
end Erdos470.Elementary
end
end

/- ## BrunWeights -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

variable {M R N : ℕ}

lemma aim_subsets (P : Finset ℕ) (x : ℕ → ℝ) :
    aim P x = ∑ S ∈ P.powerset, (-1:ℝ)^S.card * ∏ p ∈ S, x p := by
  unfold aim
  have h := prod_one_add (f:=fun p => -x p) P
  simpa only [sub_eq_add_neg,prod_neg] using h

lemma density_identity (z N : ℕ) (hd : rad z.primesLE ∣ N) :
    (∑ n ∈ Ioc 0 N, rho z n) = (N:ℝ)*density z.primesLE := by
  simp_rw [← aim_flag,aim_subsets]
  unfold density
  rw [aim_subsets,mul_sum,sum_comm]
  apply sum_congr rfl
  intro S hS
  have hp := (primeSet_primesLE z).sub (mem_powerset.mp hS)
  have hd' : rad S ∣ N := (rad_dvd (mem_powerset.mp hS)).trans hd
  simp_rw [prod_flag hp]
  rw [← mul_sum,sum_boole,Nat.Ioc_filter_dvd_card_eq_div,
      Nat.cast_div hd' (Nat.cast_ne_zero.mpr (rad_pos hp).ne'), prod_reci]
  ring

lemma density_upper (hz : 1 ≤ z) : density z.primesLE ≤ 4/log ((z:ℝ)+1) := by
  let N := rad z.primesLE * z^4
  have h₁ := rad_pos (primeSet_primesLE z)
  have h₂ : z^4 ≤ N := Nat.le_mul_of_pos_left _ h₁
  have h₃ : (0:ℝ)<N := by unfold N; positivity
  have hr := rho_upper 0 hz (le_refl z) h₂
  rw [zero_add,density_identity z N (dvd_mul_right _ _)] at hr
  apply le_of_mul_le_mul_left _ h₃
  rwa [← mul_div_assoc,mul_comm (N:ℝ) 4]

lemma Pack.sup_bounds (b : Pack z.primesLE z L A u v) (hz : 1 ≤ z) (ha : 1 ≤ A) :
    mean z.primesLE u ≤ 8/log ((z:ℝ)+1) ∧
      mean z.primesLE v ≤ 4*exp (-A*L)/log ((z:ℝ)+1) := by
  have hp := primeSet_primesLE z
  have hd := density_upper hz
  have he := b.tiny
  unfold small at he
  constructor
  · have h : mean z.primesLE v ≤ density z.primesLE :=
      he.trans (mul_le_of_le_one_left hp.nonneg (level_one ha L))
    linarith only [(b.bracket.bounds hp).2.1,h,hd,
      show 8/log ((z:ℝ)+1) = 2*(4/log ((z:ℝ)+1)) by ring]
  · refine he.trans ((mul_le_mul_of_nonneg_left hd (level_pos _ _).le).trans_eq ?_)
    unfold level
    ring

lemma pack_range (hz : 2 ≤ z) (hL : 1 ≤ L) (hR : z^(20*L) ≤ R) :
    z^(4*L+6)*z ≤ R := by
  rw [← pow_succ]
  exact (Nat.pow_le_pow_right (by omega) (by omega : 4*L+6+1 ≤ 20*L)).trans hR

lemma Pack.weights (b : Pack z.primesLE z L A u v) (hz : 2 ≤ z) (hL : 1 ≤ L)
    (ha : 1 ≤ A) (hR : z^(20*L) ≤ R) :
    Weights z L R A (encode z.primesLE u) (encode z.primesLE v) := by
  have hp := primeSet_primesLE z
  have h₁ := pack_range hz hL hR
  have hm : z^(4*L+6) ≤ R := (Nat.le_mul_of_pos_right _ (by omega)).trans h₁
  have hcf : (z:ℝ) ≥ 1 := by exact_mod_cast (by omega : 1 ≤ z)
  have bounds := b.sup_bounds (by omega) ha
  constructor
  · intro n
    rw [encode_value hp b.supU hm,← aim_flag]
    exact (b.bracket.encloses _ (flag_reach _ n)).1
  · intro n
    rw [encode_value hp b.supU hm,encode_value hp b.supV hm,← aim_flag]
    exact (b.bracket.encloses _ (flag_reach _ n)).2
  · exact (encode_mass hp b.supU hm (by norm_num) b.sizeU).trans
      (by rw [mul_one]; exact_mod_cast hm)
  · exact (encode_mass hp b.supV hm (by positivity) b.sizeV).trans (by exact_mod_cast h₁)
  · rw [encode_mean hp b.supU hm]
    exact bounds.1
  · rw [encode_mean hp b.supV hm]
    exact bounds.2

end Brun

end Erdos470.Elementary
end
end

/- ## BrunMajor -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

variable {R : ℕ} {W a : ℝ}

end Brun

theorem eventually_log_floor {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ ⌊(X:ℝ)^a⌋₊ ∧ log (X:ℝ) ≤ (⌊(X:ℝ)^a⌋₊:ℝ) := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually ((isLittleO_log_rpow_atTop ha).bound
    (by norm_num : (0:ℝ)<1/2)),(tendsto_rpow_atTop ha |>.comp ht).eventually
      (eventually_ge_atTop 2)] with X hX h
  change (2:ℝ) ≤ (X:ℝ)^a at h
  change ‖log (X:ℝ)‖ ≤ (1/2:ℝ)*‖(X:ℝ)^a‖ at hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ (X:ℝ)^a)] at hX
  exact ⟨Nat.le_floor (by simpa using h),
    by linarith [le_abs_self (log (X:ℝ)), Nat.lt_floor_add_one ((X:ℝ)^a)]⟩

end Erdos470.Elementary
end
end

/- ## TransferDefs -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

def sample (X : ℕ) := Ioc 0 (X^2)
def total (X : ℕ) (F : ℕ → ℂ) := ∑ n ∈ sample X, F n
def progression (X : ℕ) (F : ℕ → ℂ) (q : ℕ) := ∑ n ∈ sample X with q ∣ n, F n
def loss (X : ℕ) (F : ℕ → ℂ) (q : ℕ) :=
  ‖progression X F q - total X F / q‖
def spread (X M : ℕ) (F : ℕ → ℂ) :=
  ∑ q ∈ Icc 1 M, (q.divisors.card:ℝ)*loss X F q
def against (X : ℕ) (F : ℕ → ℂ) :=
  (log (X:ℝ):ℂ) * ∑ n ∈ sample X with n.Prime, F n

def multilinear (z N k : ℕ) (F : ℕ → ℂ) :=
  ∑ v ∈ tapes z N (Fin k), F (∏ i, v i)

/-- Support and size of a normalized test function. -/
structure Envelope (X : ℕ) (C : ℝ) (F : ℕ → ℂ) (G : ℕ → ℝ) : Prop where
  cover : ∀ n, ‖F n‖ ≤ G n
  bounds : ∀ n, G n ≠ 0 → (X:ℝ) ≤ C*n ∧ (n:ℝ) ≤ C*X
  size : ∀ n, G n ≤ C/(X:ℝ)^(0.65:ℝ)
  mass : (∑ n ∈ sample X, G n) ≤ C
  exact_count : ∀ q : ℕ, 1 ≤ q → |(∑ n ∈ sample X with q ∣ n, G n) -
    (∑ n ∈ sample X, G n)/(q:ℝ)| ≤ C/(X:ℝ)^(0.65:ℝ)

lemma Envelope.nonneg (h : Envelope X C F G) (n : ℕ) : 0 ≤ G n :=
  (norm_nonneg _).trans (h.cover n)

lemma Envelope.where (h : Envelope X C F G) {n : ℕ} (hn : F n ≠ 0) :
    (X:ℝ) ≤ C*n ∧ (n:ℝ) ≤ C*X :=
  h.bounds n ((norm_pos_iff.mpr hn).trans_le (h.cover n)).ne'

lemma Envelope.mem (h : Envelope X C F G) (hX : 1 < (X:ℝ)) (hc : C ≤ X)
    {n : ℕ} (hn : F n ≠ 0) : n ∈ sample X := by
  obtain ⟨h₁,h₂⟩ := h.where hn
  rw [sample,mem_Ioc]
  constructor
  · by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at h₁
    linarith
  · have hh := h₂.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [← sq] at hh
    exact_mod_cast hh

lemma Envelope.zero (h : Envelope X C F G) (hX : 1 < (X:ℝ)) (hc : C ≤ X)
    {n : ℕ} (hn : n ∉ sample X) : F n = 0 :=
  by_contra fun he => hn (h.mem hX hc he)

/-- Group an ordered factorization by its product. -/
lemma products_eq {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset (ι → ℕ)}
    (X : ℕ) (F : ℕ → ℂ) (hf : ∀ n, n ∉ sample X → F n = 0) :
    (∑ v ∈ S, F (∏ i, v i)) =
      ∑ n ∈ sample X, ((fiber S n).card:ℂ) * F n := by
  have he := sum_fiberwise_eq_sum_filter S (sample X) (fun v => ∏ i, v i)
    (fun v => F (∏ i, v i))
  rw [← sum_subset (filter_subset (fun v => (∏ i, v i) ∈ sample X) S)
    (fun v hv h => hf _ (fun he' => h (mem_filter.mpr ⟨hv,he'⟩))),← he]
  refine sum_congr rfl ?_
  intro n _
  have hx : ∀ v ∈ fiber S n, F (∏ i, v i) = F n :=
    fun v hv => congrArg F (mem_filter.mp hv).2
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl hx

lemma multi_eq (X z k : ℕ) (F : ℕ → ℂ) (hf : ∀ n, n ∉ sample X → F n = 0) :
    multilinear z (X^2) k F =
    ∑ n ∈ sample X, ((term z ^ k) n:ℂ) * F n := by
  rw [multilinear,products_eq X F hf]
  refine sum_congr rfl ?_
  intro n hn
  rw [formula_card z k (mem_Ioc.mp hn).2,Complex.ofReal_natCast]

lemma expanded (X z K : ℕ) (F : ℕ → ℂ) (hf : ∀ n, n ∉ sample X → F n = 0) :
    (∑ n ∈ sample X, (expansion z K n:ℂ) * F n) =
      ∑ j ∈ range K, (coeff j:ℂ) * multilinear z (X^2) (j+1) F := by
  simp_rw [expansion,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,
    multi_eq _ _ _ F hf,mul_sum,← mul_assoc]
  rw [sum_comm]

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortTarget -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic

def shortPhase (X : ℕ) (c β : ℝ) (n : ℕ) :=
  phase (c * ((n:ℝ)-X)^2 / (2*X) + β*((n:ℝ)-X))

def short (X H u v : ℕ) (c β : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Ioc u v then shortPhase X c β n / H else 0

structure LocalRange (X H u v : ℕ) (e : ℝ) : Prop where
  lower : (X:ℝ)^(0.665:ℝ) ≤ H
  upper : (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e)
  left : X-4*H ≤ u
  order : u ≤ v
  right : v ≤ X+4*H

end Transfer
end Erdos470.Elementary
end
end

/- ## TransferWeight -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

def atFactor {V : Type} [AddCommMonoid V] [Module ℝ V]
    (X d : ℕ) (f : ℕ → V) (w : ℕ → ℝ) :=
  ∑ r ∈ sample X, w r • f (d*r)

lemma progression_id {V : Type} [AddCommMonoid V] {f : ℕ → V}
    (hf : ∀ n, n ∉ sample X → f n = 0) (hd : 1 ≤ d) (e : ℕ) :
    (∑ r ∈ sample X with e ∣ r, f (d*r)) =
      ∑ n ∈ sample X with d*e ∣ n, f n := by
  let S := (sample X).filter (fun r => e ∣ r)
  let T := S.filter (fun r => d*r ∈ sample X)
  have he : (∑ r ∈ T, f (d*r)) = (∑ r ∈ S, f (d*r)) := by
    apply sum_subset (filter_subset _ _)
    intro r hr hn
    exact hf _ (fun h => hn (mem_filter.mpr ⟨hr,h⟩))
  rw [← he]
  refine sum_bij (fun r _ => d*r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    obtain ⟨hs,hm⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hm,Nat.mul_dvd_mul_left d (mem_filter.mp hs).2⟩
  · intro r _ t _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hm,u,rfl⟩ := mem_filter.mp hn
    rw [mul_assoc] at hm ⊢
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hm
    refine ⟨e*u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_right _ _⟩,hm⟩,rfl⟩
    · exact Nat.pos_of_mul_pos_left hp
    · exact (Nat.le_mul_of_pos_left _ hd).trans hu

lemma atFactor_id {V : Type} [AddCommMonoid V] [Module ℝ V] {f : ℕ → V}
    (hf : ∀ n, n ∉ sample X → f n = 0) (hd : 1 ≤ d) (c : ℕ → ℝ) :
    atFactor X d f (divisorSum R c) =
      ∑ e ∈ Icc 1 R, c e • (∑ n ∈ sample X with d*e ∣ n, f n) := by
  simp only [atFactor,divisorSum,sum_smul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [← sum_filter,← progression_id hf hd e,smul_sum,sum_filter]
  simp [ite_smul]

lemma Envelope.Gzero (h : Envelope X C F G) (hX : 1 < (X:ℝ)) (hc : C ≤ X)
    (n : ℕ) (hn : n ∉ sample X) : G n = 0 := by
  by_contra he
  obtain ⟨ha,hb⟩ := h.bounds _ he
  apply hn
  rw [sample,mem_Ioc]
  constructor
  · by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',Nat.cast_zero,mul_zero] at ha
    linarith
  · have hh := hb.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [← sq] at hh
    exact_mod_cast hh

lemma Envelope.divisor_upper (h : Envelope X C F G) (hX : 1 < (X:ℝ)) (hc : C ≤ X)
    (hd : 1 ≤ d) {c : ℕ → ℝ} (hu : average R c ≤ μ)
    (hm : (∑ e ∈ Icc 1 R, |c e|) ≤ R) (hp : 0 ≤ μ) :
    atFactor X d G (divisorSum R c) ≤
    μ*C/d + R*(C/(X:ℝ)^(0.65:ℝ)) := by
  let S := ∑ n ∈ sample X, G n
  have hS : 0 ≤ S := sum_nonneg (fun n _ => h.nonneg _)
  have h₀ : 0 ≤ C := hS.trans h.mass
  have h₁ : average R c * S/d ≤ μ*C/d := by
    exact div_le_div_of_nonneg_right (mul_le_mul hu h.mass hS hp) (by positivity)
  have he : atFactor X d G (divisorSum R c) - average R c * S/d =
      ∑ e ∈ Icc 1 R, c e * ((∑ n ∈ sample X with d*e ∣ n, G n) - S/(d*e:ℕ)) := by
    rw [atFactor_id (h.Gzero hX hc) hd,average,sum_mul,sum_div,← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    have he' := (mem_Icc.mp he).1
    rw [Nat.cast_mul,smul_eq_mul]
    ring
  have h₂ : atFactor X d G (divisorSum R c) - average R c * S/d ≤ R*(C/(X:ℝ)^(0.65:ℝ)) := by
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ C/(X:ℝ)^(0.65:ℝ)))
    rw [sum_mul]
    refine sum_le_sum ?_
    intro e he'
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (h.exact_count _ (Nat.mul_pos hd (mem_Icc.mp he').1)) (abs_nonneg _)
  linarith only [h₁,h₂]

lemma atFactor_compare (h : Envelope X C F G) {w v : ℕ → ℝ} (d : ℕ)
    (hv : ∀ r, |w r| ≤ v r) :
    ‖atFactor X d F w‖ ≤ atFactor X d G v := by
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro r _
  rw [norm_smul,Real.norm_eq_abs,smul_eq_mul]
  exact mul_le_mul (hv r) (h.cover _) (norm_nonneg _) ((abs_nonneg _).trans (hv _))

lemma atFactor_sub {w v : ℕ → ℝ} :
    atFactor X d F w - atFactor X d F v = atFactor X d F (fun r => w r - v r) := by
  simp only [atFactor,sub_smul,sum_sub_distrib]

structure Rule (z R : ℕ) (μ ν : ℝ) (u v : ℕ → ℝ) : Prop where
  upper : ∀ n, rho z n ≤ divisorSum R u n
  error : ∀ n, divisorSum R u n - rho z n ≤ divisorSum R v n
  mass : (∑ e ∈ Icc 1 R, |u e|) ≤ R
  err_mass : (∑ e ∈ Icc 1 R, |v e|) ≤ R
  bound : ∀ e, |u e| ≤ 1
  mean : |average R u| ≤ μ
  err_mean : average R v ≤ ν
  err_pos : 0 ≤ ν

variable {u v : ℕ → ℝ}

lemma Rule.pos (r : Rule z R μ ν u v) : 0 ≤ μ := (abs_nonneg _).trans r.mean

lemma Rule.upper_R (r : Rule z R μ ν u v) (h : Envelope X C F G)
    (hX : 1 < (X:ℝ)) (hc : C ≤ X) (hd : 1 ≤ d) :
    atFactor X d G (rho z) ≤ μ*C/d + R*(C/(X:ℝ)^(0.65:ℝ)) := by
  refine le_trans ?_ (h.divisor_upper hX hc hd ((le_abs_self _).trans r.mean) r.mass r.pos)
  refine sum_le_sum ?_
  intro i _
  exact mul_le_mul_of_nonneg_right (r.upper i) (h.nonneg _)

lemma Rule.err_R (r : Rule z R μ ν u v) (h : Envelope X C F G)
    (hX : 1 < (X:ℝ)) (hc : C ≤ X) (hd : 1 ≤ d) :
    ‖atFactor X d F (rho z) - atFactor X d F (divisorSum R u)‖ ≤
      ν*C/d + R*(C/(X:ℝ)^(0.65:ℝ)) := by
  rw [norm_sub_rev,atFactor_sub]
  refine le_trans (atFactor_compare h d (v:=divisorSum R v) ?_)
    (h.divisor_upper hX hc hd r.err_mean r.err_mass r.err_pos)
  intro i
  rw [abs_of_nonneg (sub_nonneg.mpr (r.upper i))]
  exact r.error i

lemma Rule.inner (r : Rule z R μ ν u v) (h : Envelope X C F G)
    (hX : 1 < (X:ℝ)) (hc : C ≤ X) (hd : 1 ≤ d) :
    ‖atFactor X d F (divisorSum R u)‖ ≤
      (∑ e ∈ Icc 1 R, loss X F (d*e)) + μ*‖total X F‖/d := by
  have he : atFactor X d F (divisorSum R u) - average R u • (total X F / d) =
      ∑ e ∈ Icc 1 R, u e • (progression X F (d*e) - total X F/(d*e:ℕ)) := by
    rw [atFactor_id (fun n hn => h.zero hX hc hn) hd,average,sum_smul,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro e _
    simp only [smul_sub,Nat.cast_mul,Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_natCast,progression]
    ring
  apply (norm_le_norm_sub_add _ (average R u • (total X F / d))).trans
  rw [he,norm_smul,Real.norm_eq_abs,norm_div,Complex.norm_natCast,← mul_div_assoc]
  apply add_le_add _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right r.mean (norm_nonneg _)) (by positivity))
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro e _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (r.bound e)

lemma Rule.full (r : Rule z R μ ν u v) (h : Envelope X C F G)
    (hX : 1 < (X:ℝ)) (hc : C ≤ X) (hd : 1 ≤ d) :
    ‖atFactor X d F (rho z)‖ ≤
      (∑ e ∈ Icc 1 R, loss X F (d*e)) + (μ*‖total X F‖+ν*C)/d + R*(C/(X:ℝ)^(0.65:ℝ)) := by
  have he := (norm_le_norm_sub_add (atFactor X d F (rho z)) (atFactor X d F (divisorSum R u))).trans
    (add_le_add (r.err_R h hX hc hd) (r.inner h hX hc hd))
  exact he.trans_eq (by ring)

lemma hasRule {L : ℕ} {A : ℝ} (hz : 2 ≤ z) (ha : 1 ≤ A)
    (hL : 40+16*exp A ≤ L) (hR : z^(20*L) ≤ R)
    (hu : 8/log ((z:ℝ)+1) ≤ μ) (hv : 4*exp (-A*L)/log ((z:ℝ)+1) ≤ ν) :
    ∃ u v, Rule z R μ ν u v := by
  have hl : 1 ≤ L := by
    have hr : (1:ℝ) ≤ L := by linarith [exp_pos A]
    exact_mod_cast hr
  obtain ⟨u,v,b⟩ := Brun.pack (by omega : 1 ≤ z) ha hL
  have w := b.weights hz hl ha hR
  have hp := Brun.primeSet_primesLE z
  refine ⟨_,_,w.upper,w.error,w.mass,w.err_mass,?_,?_,w.err_mean.trans hv,?_⟩
  · intro e
    rw [Brun.encode]
    split
    · rename_i h
      obtain ⟨S,hS,rfl⟩ := mem_image.mp h
      rw [Brun.factors (hp.sub (mem_powerset.mp hS))]
      exact b.sizeU _ (mem_powerset.mp hS)
    · simp
  · have hm := (Nat.le_mul_of_pos_right (z^(4*L+6)) (by omega : 0 < z)).trans
        (Brun.pack_range hz hl hR)
    have hn := hp.nonneg.trans (b.bracket.bounds hp).1
    have ht : 0 ≤ average R (Brun.encode z.primesLE u) := by
      rw [Brun.encode_mean hp b.supU hm]
      exact hn
    rw [abs_of_nonneg ht]
    exact w.mean.trans hu
  · exact (div_nonneg (by positivity) (log_nonneg (by simp))).trans hv

end Transfer
end Erdos470.Elementary
end
end

/- ## TransferMark -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

def before (z N M : ℕ) (i : Fin (k+1)) :=
  (tapes z N (Fin k)).filter (fun v => ∀ j : Fin k, i.succAbove j < i → v j ≤ M)
def firstLarge (M : ℕ) (v : Fin (k+1) → ℕ) (i : Fin (k+1)) : Prop :=
  M < v i ∧ ∀ j : Fin (k+1), j < i → v j ≤ M

open scoped Classical in
lemma mark_one (M : ℕ) (v : Fin (k+1) → ℕ) (c : ℂ) :
    (if ∀ i, v i ≤ M then c else 0) +
      (∑ i : Fin (k+1), if firstLarge M v i then c else 0) = c := by
  by_cases h : ∀ i, v i ≤ M
  · rw [if_pos h]
    simp [firstLarge,not_lt_of_ge (h _)]
  rw [if_neg h, zero_add]
  push Not at h
  let S := univ.filter fun i => M < v i
  have hs : S.Nonempty := by
    obtain ⟨u,hu⟩ := h
    exact ⟨u,mem_filter.mpr ⟨mem_univ u,hu⟩⟩
  let i := S.min' hs
  have hf : firstLarge M v i := by
    refine ⟨(mem_filter.mp (min'_mem S hs)).2,?_⟩
    intro j hj
    exact le_of_not_gt (fun he => hj.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_univ j,he⟩)))
  rw [sum_eq_single i _ (by simp),if_pos hf]
  intro j _ hji
  apply if_neg
  intro hj
  rcases lt_or_gt_of_ne hji with hl|hl
  · exact hj.1.not_ge (hf.2 j hl)
  · exact hf.1.not_ge (hj.2 i hl)

lemma mem_restriction {z N M k : ℕ} {v : Fin k → ℕ} (h : M ≤ N) :
    v ∈ tapes z M (Fin k) ↔ v ∈ tapes z N (Fin k) ∧ ∀ i, v i ≤ M := by
  simp only [mem_tapes,mem_choices]
  exact ⟨fun h' => ⟨fun i => ⟨(h' i).1,(h' i).2.1.trans h,(h' i).2.2⟩,
    fun i => (h' i).2.1⟩,fun h' i => ⟨(h'.1 i).1,h'.2 i,(h'.1 i).2.2⟩⟩

open scoped Classical in
lemma split_large (h : M ≤ N) (z k : ℕ) (F : ℕ → ℂ) :
    multilinear z N (k+1) F = multilinear z M (k+1) F +
      ∑ i : Fin (k+1), ∑ v ∈ tapes z N (Fin (k+1)) with firstLarge M v i, F (∏ j, v j) := by
  have ht : tapes z M (Fin (k+1)) =
      (tapes z N (Fin (k+1))).filter (fun v => ∀ i, v i ≤ M) := by
    ext v
    rw [mem_filter,mem_restriction h]
  unfold multilinear
  rw [ht]
  simp only [sum_filter]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro v _
  exact (mark_one M v _).symm

def select (z M r : ℕ) := if M < r then rho z r else 0

lemma select_sum {f : ℕ → ℂ} (hM : 1 ≤ M) (z X : ℕ) :
    (∑ r ∈ choices z (X^2) with M < r, f r) =
    ∑ r ∈ sample X, select z M r • f r := by
  classical
  have h : (choices z (X^2)).filter (M < ·) =
      (sample X).filter (fun r => M < r ∧ Rough z r) := by
    ext r
    simp only [mem_filter,mem_choices,sample,mem_Ioc]
    grind
  rw [h,sum_filter]
  apply sum_congr rfl
  intro r _
  unfold select rho
  split_ifs <;> simp_all

open scoped Classical in
lemma mark_reindex (z M N : ℕ) (i : Fin (k+1)) (F : ℕ → ℂ) :
    (∑ v ∈ tapes z N (Fin (k+1)) with firstLarge M v i, F (∏ j, v j)) =
      ∑ u ∈ before z N M i, ∑ r ∈ choices z N with M < r, F ((∏ j, u j)*r) := by
  rw [← sum_product' ]
  refine sum_bij' (fun v _ => ((fun j => v (i.succAbove j)),v i))
    (fun p _ => i.insertNth (α:=fun _ => ℕ) p.2 p.1) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨ht,hf⟩ := mem_filter.mp hv
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_tapes.mpr (fun j =>
      mem_tapes.mp ht (i.succAbove j)),fun j hj => hf.2 _ hj⟩,
      mem_filter.mpr ⟨mem_tapes.mp ht i,hf.1⟩⟩
  · rintro ⟨u,r⟩ hh
    obtain ⟨h₁,h₂⟩ := mem_product.mp hh
    obtain ⟨ht,hv⟩ := mem_filter.mp h₁
    obtain ⟨hr,hm⟩ := mem_filter.mp h₂
    refine mem_filter.mpr ⟨mem_tapes.mpr ?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        simpa using hr
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
      simpa using mem_tapes.mp ht l
    · simpa using hm
    · intro j hj
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj.ne
      simpa using hv l hj
  · exact fun v _ => i.insertNth_self_removeNth v
  · rintro ⟨u,r⟩ _
    simp
  · intro v _
    rw [Fin.prod_univ_succAbove v i,mul_comm]

lemma marked (hM : 1 ≤ M) (h : M ≤ X^2) (z k : ℕ) (F : ℕ → ℂ) :
    multilinear z (X^2) (k+1) F - multilinear z M (k+1) F =
    ∑ i : Fin (k+1), ∑ u ∈ before z (X^2) M i,
      atFactor X (∏ j, u j) F (select z M) := by
  classical
  rw [split_large h,add_sub_cancel_left]
  refine sum_congr rfl ?_
  intro i _
  rw [mark_reindex]
  exact sum_congr rfl (fun u _ => select_sum (f:=fun r => F ((∏ j, u j)*r)) hM z X)

end Transfer
end Erdos470.Elementary
end
end

/- ## TransferBounds -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

variable {D B P : ℕ} {u v : ℕ → ℝ}

lemma selected_zero (h : Envelope X C F G) (hh : C*X < ((D:ℝ)+1)*(M+1:ℝ))
    (hd : D < d) (z : ℕ) :
    atFactor X d F (select z M) = 0 := by
  apply sum_eq_zero
  intro r _
  unfold select
  split
  · rename_i hr
    have he : F (d*r) = 0 := by
      by_contra he
      have hu := (h.where he).2
      rw [Nat.cast_mul] at hu
      have h₁ : (D:ℝ)+1 ≤ d := by exact_mod_cast hd
      have h₂ : (M:ℝ)+1 ≤ r := by exact_mod_cast hr
      exact hh.not_ge ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans hu)
    rw [he,smul_zero]
  · rw [zero_smul]

lemma selected_eq (h : Envelope X C F G) (hc : 1 ≤ C) (hl : C*d*M < (X:ℝ)) (z : ℕ) :
    atFactor X d F (select z M) = atFactor X d F (rho z) := by
  refine sum_congr rfl ?_
  intro r _
  unfold select
  split
  · rfl
  · rename_i hr
    have he : F (d*r) = 0 := by
      by_contra he
      have hu := (h.where he).1
      rw [Nat.cast_mul,← mul_assoc] at hu
      exact hl.not_ge (hu.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (not_lt.mp hr)) (by positivity)))
    simp [he]

lemma select_abs (z M r : ℕ) : |select z M r| ≤ rho z r := by
  unfold select
  split
  · exact (abs_of_nonneg (rho_nonneg _ _)).le
  · simpa using rho_nonneg z r

def remainder (X R D : ℕ) (μ C : ℝ) :=
  R*(C/(X:ℝ)^(0.65:ℝ)) + μ*C^3/D

lemma Rule.selected (r : Rule z R μ ν u v) (h : Envelope X C F G)
    (hX : 1 < (X:ℝ)) (hC : 1 ≤ C) (hc : C ≤ X)
    (hd : 1 ≤ d) (hD : 1 ≤ D) (hM : 1 ≤ M) (hh : (D:ℝ)*M ≤ C*X) :
    ‖atFactor X d F (select z M)‖ ≤
      (∑ e ∈ Icc 1 R, loss X F (d*e)) + (μ*‖total X F‖+ν*C)/d +
        remainder X R D μ C := by
  have hp := r.pos
  have hν := r.err_pos
  have h₁ : 0 ≤ ∑ e ∈ Icc 1 R, loss X F (d*e) := sum_nonneg fun _ _ => norm_nonneg _
  unfold remainder
  by_cases hl : C*d*M < (X:ℝ)
  · rw [selected_eq h hC hl]
    exact (r.full h hX hc hd).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  have h' : (D:ℝ) ≤ C^2*d := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<M)
    exact hh.trans ((mul_le_mul_of_nonneg_left (not_lt.mp hl)
      (by positivity : 0 ≤ C)).trans_eq (by ring))
  have he : μ*C/d ≤ μ*C^3/D := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ μ*C)).trans_eq (by ring)
  have hx : 0 ≤ (μ*‖total X F‖+ν*C)/d := by positivity
  exact (atFactor_compare h d (select_abs z M)).trans
    ((r.upper_R h hX hc hd).trans (by linarith only [h₁,he,hx]))

lemma spread_sum (hP : D*R ≤ P) (X : ℕ) (F : ℕ → ℂ) :
    (∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 R, loss X F (d*e)) ≤ spread X P F := by
  let S := (Icc 1 D) ×ˢ (Icc 1 R)
  let f : ℕ × ℕ → ℕ := fun x => x.1*x.2
  have hu : ∀ x ∈ S, f x ∈ Icc 1 P := by
    intro x hx
    obtain ⟨hd,he⟩ := mem_product.mp hx
    obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
    obtain ⟨he,he'⟩ := mem_Icc.mp he
    exact mem_Icc.mpr ⟨Nat.mul_pos hd he,(Nat.mul_le_mul hd' he').trans hP⟩
  rw [← sum_product',← sum_fiberwise_of_maps_to hu]
  refine sum_le_sum ?_
  intro q hq
  have hq' := (mem_Icc.mp hq).1
  let T := S.filter (fun x => f x = q)
  have hc : T.card ≤ q.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      have he : x.1*x.2 = q := (mem_filter.mp hx).2
      exact Nat.mem_divisors.mpr ⟨⟨_,he.symm⟩,by omega⟩
    · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
      change a = c at he
      subst c
      have hab : a*b = q := (mem_filter.mp hp).2
      have had : a*d = q := (mem_filter.mp hq).2
      have ha : 0 < a := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha (hab.trans had.symm))
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (by exact norm_nonneg _ : 0 ≤ loss X F q))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun x hx => le_of_eq (congrArg (loss X F) (mem_filter.mp hx).2))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset (ι → ℕ)}

def multiplicity (K : ℕ) := (2^K:ℕ)^K
def volume (K : ℕ) := exp K * (2*exp 1)^K

lemma tape_fiber_bound (hs : S ⊆ tapes z N ι) (hk : Fintype.card ι ≤ K)
    (hn : d < (z+1)^K) :
    (fiber S d).card ≤ multiplicity K := by
  by_cases h : (fiber S d).Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨hm,he⟩ := mem_filter.mp hv
    have hr : Rough z d := he ▸ tape_rough (hs hm)
    apply (fiber_bound hs d).trans
    exact (Nat.pow_le_pow_left (hr.card_bound K hn) _).trans
      (Nat.pow_le_pow_right (by positivity) hk)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

lemma tape_group (hs : S ⊆ tapes z N ι) (hk : Fintype.card ι ≤ K)
    (hD : D < (z+1)^K) (hd : ∀ v ∈ S, ∏ i, v i ≤ D)
    {w : ℕ → ℝ} (hw : ∀ d, 0 ≤ w d) :
    (∑ v ∈ S, w (∏ i, v i)) ≤ multiplicity K * ∑ d ∈ sift z D, w d := by
  have hu : ∀ v ∈ S, (∏ i, v i) ∈ sift z D :=
    fun v hv => mem_sift.mpr ⟨tape_pos (hs hv),hd v hv,tape_rough (hs hv)⟩
  rw [← sum_fiberwise_of_maps_to hu,mul_sum]
  refine sum_le_sum ?_
  intro d hd'
  have hb := tape_fiber_bound hs hk ((mem_sift.mp hd').2.1.trans_lt hD)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (hw d))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun x hx => le_of_eq (congrArg w (mem_filter.mp hx).2))

lemma tape_group_spread (hs : S ⊆ tapes z N ι) (hk : Fintype.card ι ≤ K)
    (hD : D < (z+1)^K) (hd : ∀ v ∈ S, ∏ i, v i ≤ D) (hP : D*R ≤ P)
    (X : ℕ) (F : ℕ → ℂ) :
    (∑ v ∈ S, ∑ e ∈ Icc 1 R, loss X F ((∏ i, v i)*e)) ≤
      (multiplicity K:ℝ)*spread X P F := by
  classical
  have hh (d : ℕ) : 0 ≤ ∑ e ∈ Icc 1 R, loss X F (d*e) := sum_nonneg fun _ _ => norm_nonneg _
  apply (tape_group hs hk hD hd hh).trans
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => hh d)).trans
      (spread_sum hP X F)) (by positivity)

lemma sift_card_le (hz : 1 ≤ z) (hD : z^4 ≤ D) :
    ((sift z D).card:ℝ) ≤ 4*D / log ((z:ℝ)+1) := by
  have h := rho_upper 0 hz (le_refl z) hD
  rw [zero_add] at h
  classical
  have he : Ioc 0 D = Icc 1 D := by ext; simp [Nat.lt_iff_add_one_le]
  rw [he] at h
  unfold rho at h
  rw [← sum_filter (p:=Rough z) (f:=fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one] at h
  exact h

lemma tape_group_card (hs : S ⊆ tapes z N ι) (hk : Fintype.card ι ≤ K)
    (hD : D < (z+1)^K) (hd : ∀ v ∈ S, ∏ i, v i ≤ D)
    (hz : 1 ≤ z) (hD' : z^4 ≤ D) :
    (S.card:ℝ) ≤ (multiplicity K:ℝ) * (4*D / log ((z:ℝ)+1)) := by
  have h₁ := tape_group hs hk hD hd (w:=fun _ => (1:ℝ)) (fun _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (sift_card_le hz hD') (by positivity))

lemma tape_group_mass (hs : S ⊆ tapes z N ι) (hk : Fintype.card ι ≤ K)
    (hD : D < (z+1)^K) (hd : ∀ v ∈ S, ∏ i, v i ≤ D)
    (hz : 1 ≤ log ((z:ℝ)+1)) :
    (∑ v ∈ S, 1/((∏ i, v i:ℕ):ℝ)) ≤ volume K := by
  have hu (v : ι → ℕ) (hv : v ∈ S) : log ((∏ i, v i:ℕ):ℝ) ≤ K*log ((z:ℝ)+1) := by
    have hp := tape_pos (hs hv)
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (hd v hv).trans hD.le)
  exact (tape_mass hz hs hu).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [one_le_exp (by norm_num : (0:ℝ)≤1)] : 1 ≤ 2*exp 1) hk)
    (exp_pos _).le)

structure Sizes (X z K R D M P : ℕ) (C : ℝ) : Prop where
  large : 1 < (X:ℝ)
  Cpos : 1 ≤ C
  Csmall : C ≤ X
  zpos : 2 ≤ z
  zlog : 1 ≤ log ((z:ℝ)+1)
  Dlower : z^4 ≤ D
  Dhigher : D < (z+1)^K
  Mlower : 1 ≤ M
  Mhigher : M ≤ X^2
  low : (D:ℝ)*M ≤ C*X
  high : C*X < ((D:ℝ)+1)*(M+1:ℝ)
  level : D*R ≤ P

def cost (X z K R D P : ℕ) (μ ν C : ℝ) (F : ℕ → ℂ) :=
  (multiplicity K:ℝ)*spread X P F +
  (μ*‖total X F‖ + ν*C)*volume K +
  (multiplicity K:ℝ) * (4*D / log ((z:ℝ)+1)) * remainder X R D μ C

theorem marked_bound (s : Sizes X z K R D M P C) (r : Rule z R μ ν u v)
    (h : Envelope X C F G) (hk : Fintype.card ι ≤ K) (hs : S ⊆ tapes z (X^2) ι) :
    ‖∑ x ∈ S, atFactor X (∏ i, x i) F (select z M)‖ ≤ cost X z K R D P μ ν C F := by
  let T := S.filter fun x => (∏ i, x i) ≤ D
  have ht : T ⊆ tapes z (X^2) ι := (filter_subset _ _).trans hs
  have hd : ∀ x ∈ T, ∏ i, x i ≤ D := fun _ hx => (mem_filter.mp hx).2
  have he : (∑ x ∈ T, atFactor X (∏ i, x i) F (select z M)) =
      ∑ x ∈ S, atFactor X (∏ i, x i) F (select z M) := by
    apply sum_subset (filter_subset _ _)
    intro x hx hh
    exact selected_zero h s.high (lt_of_not_ge fun h' => hh (mem_filter.mpr ⟨hx,h'⟩)) z
  rw [← he]
  have hz := s.zpos
  have hc := s.Cpos
  have hμ := r.pos
  have hν := r.err_pos
  have hD := s.Dlower
  have hp : 1 ≤ D := (by positivity : 0 < z^4).trans_le hD
  have h₁ := tape_group_spread ht hk s.Dhigher hd s.level X F
  have h₂ := tape_group_mass ht hk s.Dhigher hd s.zlog
  have h₃ := tape_group_card ht hk s.Dhigher hd (by omega) s.Dlower
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s:=T) (fun x hx => r.selected h s.large hc s.Csmall
    (tape_pos (ht hx)) hp s.Mlower s.low)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  unfold cost
  refine add_le_add (add_le_add h₁ ?_) (mul_le_mul_of_nonneg_right h₃ ?_)
  · apply le_trans _ (mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ μ * ‖total X F‖ + ν*C))
    simp only [mul_sum,← mul_div_assoc,mul_one,le_refl]
  · unfold remainder
    positivity

theorem long_bound (s : Sizes X z K R D M P C) (r : Rule z R μ ν u v)
    (h : Envelope X C F G) (hk : k ≤ K) :
    ‖multilinear z (X^2) (k+1) F - multilinear z M (k+1) F‖ ≤
      ((k:ℝ)+1)*cost X z K R D P μ ν C F := by
  rw [marked s.Mlower s.Mhigher]
  apply (norm_sum_le _ _).trans
  have hu : (∑ _ : Fin (k+1), cost X z K R D P μ ν C F) =
      ((k:ℝ)+1)*cost X z K R D P μ ν C F := by simp
  rw [← hu]
  exact sum_le_sum (fun i _ => marked_bound s r h (by simpa using hk) (filter_subset _ _))

end Transfer
end Erdos470.Elementary
end
end

/- ## TransferPrime -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

variable {D P : ℕ} {u v : ℕ → ℝ}

/-- We also keep the hypothesis X/C > z explicit so that all supporting
primes pass the preliminary sieve. -/
structure Located (X z K : ℕ) (C : ℝ) : Prop where
  pos : 1 ≤ C
  hx : 1 < (X:ℝ)
  lower : C*↑z < (X:ℝ)
  zlarge : 1 ≤ log ((z:ℝ)+1)
  hz : 2 ≤ z
  upper : X^2 < (z+1)^K

lemma Located.above (s : Located X z K C) (h : Envelope X C F G)
    {n : ℕ} (hf : F n ≠ 0) : z < n := by
  have ha := s.lower.trans_le (h.where hf).1
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left ha (zero_le_one.trans s.pos))

lemma Located.prime (s : Located X z K C) (h : Envelope X C F G)
    {n : ℕ} (hf : F n ≠ 0) (hs : n ∈ sample X) (hp : n.Prime) :
    expansion z K n = 1 := by
  have h₁ := s.above h hf
  have hr : Rough z n := by
    intro p hpp hle hd
    have he := (Nat.prime_dvd_prime_iff_eq hpp hp).mp hd
    omega
  rw [formula ((mem_Ioc.mp hs).2.trans_lt s.upper) hp.one_lt,
    ArithmeticFunction.vonMangoldt_apply_prime hp,show rho z n = 1 from if_pos hr,one_mul,
    div_self (log_pos (by exact_mod_cast hp.one_lt)).ne']

lemma Located.pow_bound (s : Located X z K C) (h : Envelope X C F G)
    {n : ℕ} (hs : n ∈ sample X) :
    ‖(expansion z K n:ℂ) * F n‖ ≤ ArithmeticFunction.vonMangoldt n *
       (C/(X:ℝ)^(0.65:ℝ)) := by
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hc := s.pos
  by_cases hf : F n = 0
  · rw [hf,mul_zero,norm_zero]
    positivity
  have h₁ := s.above h hf
  have hl : 1 ≤ log (n:ℝ) := s.zlarge.trans
    (log_le_log (by positivity) (show (z:ℝ)+1 ≤ n by exact_mod_cast h₁))
  have hn : 1 < n := (by have := s.hz; omega)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,formula ((mem_Ioc.mp hs).2.trans_lt s.upper) hn]
  refine mul_le_mul ?_ ((h.cover n).trans (h.size n)) (norm_nonneg _) hΛ
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (rho_nonneg _ _) hΛ) (zero_le_one.trans hl))]
  exact (div_le_self (mul_nonneg (rho_nonneg _ _) hΛ) hl).trans
    (mul_le_of_le_one_left hΛ (rho_le_one _ _))

def primeTail (X : ℕ) (C : ℝ) :=
  2 * √(C*X) * log (C*X) * (C/(X:ℝ)^(0.65:ℝ))

lemma Located.tail (s : Located X z K C) (h : Envelope X C F G) :
    ‖(∑ n ∈ sample X, (expansion z K n:ℂ) * F n) -
      ∑ n ∈ sample X with n.Prime, F n‖ ≤ primeTail X C := by
  let S := (sample X).filter fun n => ¬n.Prime
  let U := S.filter fun n => F n ≠ 0
  have hp : (∑ n ∈ sample X with n.Prime, (expansion z K n:ℂ) * F n) =
      ∑ n ∈ sample X with n.Prime, F n := by
    refine sum_congr rfl ?_
    intro n hn
    by_cases hf : F n = 0
    · simp [hf]
    rw [s.prime h hf (mem_filter.mp hn).1 (mem_filter.mp hn).2]
    simp
  have he : (∑ n ∈ U, (expansion z K n:ℂ) * F n) = ∑ n ∈ S, (expansion z K n:ℂ) * F n := by
    apply sum_subset (filter_subset _ _)
    intro n hn he
    have hf : F n = 0 := by exact not_ne_iff.mp (fun hh => he (mem_filter.mpr ⟨hn,hh⟩))
    rw [hf,mul_zero]
  have hh := sum_filter_add_sum_filter_not (sample X) Nat.Prime (fun n => (expansion z K n:ℂ)*F n)
  rw [hp] at hh
  rw [← hh,add_sub_cancel_left,← he]
  have ht : U ⊆ (Ioc 0 ⌊C*X⌋₊).filter (fun n => ¬n.Prime) := by
    intro n hn
    obtain ⟨hs,hf⟩ := mem_filter.mp hn
    obtain ⟨hm,hp⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,Nat.le_floor (h.where hf).2⟩,hp⟩
  have hc := s.pos
  have hX : 1 ≤ C*X := one_le_mul_of_one_le_of_one_le hc s.hx.le
  have ht' := Chebyshev.psi_sub_theta_le hX
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at ht'
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s:=U) (fun n hn =>
    s.pow_bound h (mem_filter.mp (mem_filter.mp hn).1).1)).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans ht')
    (by positivity)

def combined (X z M K : ℕ) (F : ℕ → ℂ) :=
  (log (X:ℝ):ℂ) * ∑ j ∈ range K, (coeff j:ℂ) * multilinear z M (j+1) F

lemma coeff_norm (k : ℕ) : ‖(coeff k:ℂ)‖ = 1/((k:ℝ)+1) := by
  rw [Complex.norm_real,Real.norm_eq_abs,coeff,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (by positivity)]

lemma Located.tail_estimate (s : Located X z K C) (h : Envelope X C F G) (hc : C ≤ X) :
    ‖against X F - combined X z (X^2) K F‖ ≤ log X * primeTail X C := by
  rw [against,combined,← expanded X z K F (fun n hn => h.zero s.hx hc hn),← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (log_pos s.hx),norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (s.tail h) (log_pos s.hx).le

lemma big_loss (s : Sizes X z K R D M P C) (r : Rule z R μ ν u v)
    (h : Envelope X C F G) :
    ‖combined X z (X^2) K F - combined X z M K F‖ ≤
      log X * K * cost X z K R D P μ ν C F := by
  rw [combined,combined,← mul_sub,← sum_sub_distrib,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (log_pos s.large),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (log_pos s.large).le
  apply (norm_sum_le _ _).trans
  have he : (K:ℝ) * cost X z K R D P μ ν C F =
      ∑ _ ∈ range K, cost X z K R D P μ ν C F := by simp
  rw [he]
  refine sum_le_sum ?_
  intro k hk
  rw [← mul_sub,norm_mul,coeff_norm,one_div,inv_mul_le_iff₀ (by positivity)]
  exact long_bound s r h (mem_range.mp hk).le

theorem reduction (t : Located X z K C) (s : Sizes X z K R D M P C)
    (r : Rule z R μ ν u v) (h : Envelope X C F G) :
    ‖against X F - combined X z M K F‖ ≤
      log X * primeTail X C + log X * K * cost X z K R D P μ ν C F :=
  (norm_sub_le_norm_sub_add_norm_sub _ (combined X z (X^2) K F) _).trans
    (add_le_add (t.tail_estimate h s.Csmall) (big_loss s r h))

lemma combined_bound {E : ℝ} (hX : 1 < (X:ℝ)) (hE : ∀ k < K,
    log (X:ℝ) * ‖multilinear z M (k+1) F‖ ≤ E) :
    ‖combined X z M K F‖ ≤ K*E := by
  rw [combined,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (log_pos hX)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (log_pos hX).le).trans
  rw [mul_sum,show K*E = ∑ _ ∈ range K, E by simp]
  apply sum_le_sum
  intro k hk
  rw [norm_mul,coeff_norm]
  have hu : 1/((k:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) hu) (log_pos hX).le).trans
    (hE k (mem_range.mp hk))

end Transfer
end Erdos470.Elementary
end
end

/- ## TransferGrowth -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

theorem ev_real (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ (X:ℝ) :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop C)

theorem ev_log (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ log (X:ℝ) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

theorem ev_pow (ha : 0 < a) (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ (X:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

theorem ev_pow_one : ∀ᶠ X : ℕ in atTop, 1 < (X:ℝ) :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 1)

theorem ev_log_pow (ha : 0 < a) : ∀ᶠ X : ℕ in atTop, log (X:ℝ) ≤ (X:ℝ)^a := by
  filter_upwards [eventually_log_floor ha] with X h
  exact h.2.trans (Nat.floor_le (by positivity))

theorem ev_smaller (hab : a < b) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C*(X:ℝ)^a ≤ (X:ℝ)^b := by
  filter_upwards [ev_pow (sub_pos.mpr hab) C,ev_pow_one] with X h hX
  rwa [Real.rpow_sub (by positivity),le_div_iff₀ (by positivity)] at h

theorem ev_ratio (hab : a < b) (C : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, C*(X:ℝ)^a ≤ η*(X:ℝ)^b := by
  filter_upwards [ev_smaller hab (C/η)] with X h
  rwa [div_mul_eq_mul_div,div_le_iff₀ hη,mul_comm _ η] at h

lemma pow_cast {x y : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ y)^n = x^(y*n) := (Real.rpow_mul_natCast hx y n).symm

lemma ev_primeTail (hc : 1 ≤ C) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, log (X:ℝ) * primeTail X C ≤ η := by
  filter_upwards [ev_pow_one,ev_real C,ev_log_pow (by norm_num : (0:ℝ) < 0.01),
      ev_ratio (by norm_num : (0.52:ℝ) < 0.65) (4*√C*C) hη] with X hX hC hw hh
  have hW := log_pos hX
  have h₁ : log (C*X) ≤ 2*log (X:ℝ) := by
    rw [log_mul (by positivity) (by positivity)]
    linarith only [log_le_log (by positivity) hC]
  have h₂ : 0 ≤ log (C*X) := log_nonneg (one_le_mul_of_one_le_of_one_le hc hX.le)
  unfold primeTail
  rw [Real.sqrt_mul (by positivity : 0 ≤ C),Real.sqrt_eq_rpow (X:ℝ)]
  calc
    _ ≤ (X:ℝ)^(0.01:ℝ) * (2*(√C*(X:ℝ)^((1:ℝ)/2))*(2*(X:ℝ)^(0.01:ℝ)) *
        (C/(X:ℝ)^(0.65:ℝ))) := by
      have hh' := h₁.trans (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))
      gcongr
    _ = (4*√C*C)*(X:ℝ)^(0.52:ℝ)/(X:ℝ)^(0.65:ℝ) := by
      rw [show (0.52:ℝ) = 0.01+1/2+0.01 by norm_num,
        Real.rpow_add (by positivity),Real.rpow_add (by positivity)]
      ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hh

lemma floor_pow_upper (hX : 1 < (X:ℝ)) (h : a * k ≤ b) :
    ⌊(X:ℝ)^a⌋₊^k ≤ ⌊(X:ℝ)^b⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) k).trans
    ((pow_cast (by positivity) _).trans_le (rpow_le_rpow_of_exponent_le hX.le h))

lemma floor_pow_lower (hX : 1 < (X:ℝ)) (hk : 1 ≤ K) (hδ : (K:ℝ)*δ = 2) :
    X^2 < (⌊(X:ℝ)^δ⌋₊+1)^K := by
  have he : ((X:ℝ)^δ)^K = (X:ℝ)^2 := by
    rw [pow_cast (by positivity),mul_comm δ,hδ]
    norm_num
  have ht := pow_lt_pow_left₀ (Nat.lt_floor_add_one ((X:ℝ)^δ)) (by positivity) (by omega : K ≠ 0)
  rw [he] at ht
  exact_mod_cast ht

variable {L D P : ℕ} {A : ℝ}

def maxProd (X : ℕ) (C a : ℝ) := ⌊C*(X:ℝ)^a⌋₊

structure Setting (δ A : ℝ) (K L : ℕ) : Prop where
  small : δ ≤ 0.001
  pos : 0 < δ
  number : (K:ℝ)*δ = 2
  k : 1 ≤ K
  cutoff : δ*((20*L:ℕ):ℝ) ≤ 0.01
  large : 1 ≤ A
  length : 40+16*exp A ≤ L

lemma ev_floor_log (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ δ*log (X:ℝ) ∧
       δ*log (X:ℝ) ≤ log ((⌊(X:ℝ)^δ⌋₊:ℝ)+1) := by
  filter_upwards [ev_log (1/δ),ev_pow_one] with X h hX
  rw [div_le_iff₀ hδ,mul_comm] at h
  refine ⟨h,?_⟩
  rw [← log_rpow (by positivity)]
  exact log_le_log (by positivity) (Nat.lt_floor_add_one _).le

lemma Setting.ev_located (t : Setting δ A K L) (hC : 1 ≤ C) :
    ∀ᶠ X : ℕ in atTop, Located X ⌊(X:ℝ)^δ⌋₊ K C := by
  filter_upwards [ev_floor_log t.pos,ev_pow_one,eventually_log_floor t.pos,
    ev_smaller (by have := t.small; linarith : δ < 1) (C+1)] with X h hX hz hc
  refine ⟨hC,hX,?_,h.1.trans h.2,hz.1,floor_pow_lower hX t.k t.number⟩
  rw [Real.rpow_one] at hc
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^δ))
    (by positivity : 0 ≤ C)).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith : C < C+1) (by positivity)).trans_le hc)

lemma prod_pow_eq (hX : 1 < (X:ℝ)) (C a : ℝ) :
    C*(X:ℝ)^a * (X:ℝ)^(1-a) = C*X := by
  rw [mul_assoc,← Real.rpow_add (by positivity),add_sub_cancel,Real.rpow_one]

lemma prod_upper (hX : 1 < (X:ℝ)) (hC : 1 ≤ C) (a : ℝ) :
    (maxProd X C a:ℝ)*⌊(X:ℝ)^(1-a)⌋₊ ≤ C*X ∧
    C*X < ((maxProd X C a:ℝ)+1)*((⌊(X:ℝ)^(1-a)⌋₊:ℝ)+1) := by
  unfold maxProd
  rw [← prod_pow_eq hX C a]
  exact ⟨mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      (by positivity) (by positivity),
    mul_lt_mul_of_pos' (Nat.lt_floor_add_one _) (Nat.lt_floor_add_one _)
      (by positivity) (by positivity)⟩

lemma prod_level (hX : 1 < (X:ℝ)) (hC : 1 ≤ C) (hc : C ≤ (X:ℝ)^(0.01:ℝ)) (a : ℝ) :
    maxProd X C a * ⌊(X:ℝ)^(0.01:ℝ)⌋₊ ≤ ⌊(X:ℝ)^(a+0.02:ℝ)⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul, maxProd]
  refine (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [show a+(0.02:ℝ) = 0.01+a+0.01 by ring,
    Real.rpow_add (by positivity),Real.rpow_add (by positivity)]
  gcongr

lemma Setting.ev_sizes (t : Setting δ A K L) (hC : 1 ≤ C)
    (ha : 0.35 ≤ a) (hb : a ≤ 0.6) :
    ∀ᶠ X : ℕ in atTop,
      Sizes X ⌊(X:ℝ)^δ⌋₊ K ⌊(X:ℝ)^(0.01:ℝ)⌋₊ (maxProd X C a)
        ⌊(X:ℝ)^(1-a)⌋₊ ⌊(X:ℝ)^(a+0.02:ℝ)⌋₊ C := by
  filter_upwards [t.ev_located hC,ev_real C,ev_pow (by norm_num : (0:ℝ)<0.01) C,
    ev_smaller (by linarith : a < 2) C] with X h hc hc' hh
  have hx := h.hx
  have hl := prod_upper hx hC a
  refine ⟨hx,hC,hc,h.hz,h.zlarge,?_,?_,?_,?_,hl.1,hl.2,prod_level hx hC hc' a⟩
  · exact (floor_pow_upper hx (by push_cast; linarith [t.small] : δ * ((4:ℕ):ℝ) ≤ a)).trans
      (Nat.floor_mono (le_mul_of_one_le_left (by positivity) hC))
  · apply lt_of_le_of_lt _ h.upper
    have hu := (Nat.floor_le (by positivity : 0 ≤ C*(X:ℝ)^a)).trans hh
    norm_num at hu
    exact_mod_cast hu
  · exact Nat.floor_pos.mpr (one_le_rpow hx.le (by linarith))
  · have hu := (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^(1-a))).trans
      (rpow_le_rpow_of_exponent_le hx.le (by linarith : 1-a ≤ 2))
    norm_num at hu
    exact_mod_cast hu

end Transfer
end Erdos470.Elementary
end
end

/- ## TransferCost -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

variable {L D P : ℕ} {A W : ℝ}

def firstLevel (δ : ℝ) := 8/δ
def secondLevel (δ A : ℝ) (L : ℕ) := 4*exp (-A*L)/δ

lemma Setting.rule (t : Setting δ A K L) (hX : 1 < (X:ℝ)) (hz : 2 ≤ ⌊(X:ℝ)^δ⌋₊)
    (hl : δ*log (X:ℝ) ≤ log ((⌊(X:ℝ)^δ⌋₊:ℝ)+1)) :
    ∃ u v, Rule ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.01:ℝ)⌋₊
      (firstLevel δ / log (X:ℝ)) (secondLevel δ A L / log (X:ℝ)) u v := by
  have hδ := t.pos
  have hw := log_pos hX
  apply hasRule hz t.large t.length (floor_pow_upper hX t.cutoff)
  · rw [firstLevel,div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hl
  · rw [secondLevel,div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hl

lemma ev_rounding (ha : a ≤ 0.6) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (⌊(X:ℝ)^(a+0.02:ℝ)⌋₊:ℝ) / (X:ℝ)^(0.65:ℝ) ≤ η := by
  filter_upwards [ev_pow_one,ev_ratio (by linarith : a+0.02 < (0.65:ℝ)) 1 hη] with X hx h
  rw [one_mul] at h
  exact (div_le_iff₀ (by positivity)).mpr ((Nat.floor_le (by positivity)).trans h)

def budget (K : ℕ) (δ μ ν C η : ℝ) :=
  η + K*((multiplicity K:ℝ)*η + (μ*η+ν*C)*volume K +
    (multiplicity K:ℝ)*(4/δ)*(C+μ*C^3)*η)

lemma remainder_le (_hX : 1 < (X:ℝ)) (hc : 1 ≤ C) (hμ : 0 ≤ μ)
    (hd : 1 ≤ D) (hp : D*R ≤ P)
    (hr : (P:ℝ) / (X:ℝ)^(0.65:ℝ) ≤ η) (hw : 1/log (X:ℝ) ≤ η) :
    (D:ℝ) * remainder X R D (μ/log (X:ℝ)) C ≤ (C+μ*C^3)*η := by
  have hD : (0:ℝ) < D := by positivity
  have h₁ : ((D:ℝ)*R)/(X:ℝ)^(0.65:ℝ) ≤ η :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity)).trans hr
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C)
  have h₃ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ μ*C^3)
  unfold remainder
  rw [mul_add,mul_div_cancel₀ _ hD.ne',add_mul]
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

lemma normalized_remainder (hX : 1 < (X:ℝ)) (hc : 1 ≤ C) (hμ : 0 ≤ μ)
    (hδ : 0 < δ) (hl : δ*log (X:ℝ) ≤ log ((z:ℝ)+1))
    (hd : 1 ≤ D) (hp : D*R ≤ P) (hr : (P:ℝ) / (X:ℝ)^(0.65:ℝ) ≤ η)
    (hw : 1/log (X:ℝ) ≤ η) (K : ℕ) :
    log (X:ℝ) * ((multiplicity K:ℝ) * (4*D / log ((z:ℝ)+1)) *
      remainder X R D (μ/log (X:ℝ)) C) ≤ (multiplicity K:ℝ)*(4/δ)*(C+μ*C^3)*η := by
  have hw' := log_pos hX
  have hh : log (X:ℝ) / log ((z:ℝ)+1) ≤ 1/δ := by
    rw [div_le_div_iff₀ ((mul_pos hδ hw').trans_le hl) hδ,one_mul,mul_comm]
    exact hl
  have hr' : 0 ≤ remainder X R D (μ/log (X:ℝ)) C := by unfold remainder; positivity
  have ha := mul_le_mul hh (remainder_le hX hc hμ hd hp hr hw)
    (mul_nonneg (by positivity : (0:ℝ) ≤ D) hr') (by positivity)
  have hha := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (multiplicity K:ℝ)*4)
  simp only [div_eq_mul_inv] at hha ⊢
  linarith only [hha]

lemma scaled_cost (s : Sizes X z K R D M P C) (hδ : 0 < δ)
    (hl : δ*log (X:ℝ) ≤ log ((z:ℝ)+1)) (hμ : 0 ≤ μ) (ν : ℝ)
    (hr : (P:ℝ) / (X:ℝ)^(0.65:ℝ) ≤ η) (hw : 1/log (X:ℝ) ≤ η)
    (ht : log (X:ℝ)*primeTail X C ≤ η)
    (hf : ‖total X F‖ ≤ η) (hs : spread X P F ≤ η/log (X:ℝ)) :
    log X * primeTail X C +
      log X * K * cost X z K R D P (μ/log X) (ν/log X) C F ≤
        budget K δ μ ν C η := by
  have hz := s.zpos
  have hD := (show 1 ≤ z^4 by exact one_le_pow₀ (by omega)).trans s.Dlower
  have hl' := normalized_remainder s.large s.Cpos hμ hδ hl hD s.level hr hw K
  have hW := log_pos s.large
  rw [mul_comm (log _) (K:ℝ),mul_assoc _ (log _),budget]
  apply add_le_add ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [cost,mul_add,mul_add]
  apply add_le_add _ hl'
  apply add_le_add
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact (le_div_iff₀ hW).mp hs) (by positivity)
  · have hV : 0 ≤ volume K := by unfold volume; positivity
    rw [← mul_assoc,mul_add,← mul_assoc,← mul_assoc _ _ C,mul_div_cancel₀ _ hW.ne',
      mul_div_cancel₀ _ hW.ne']
    exact mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left hf hμ) _) hV

theorem volume_le (K : ℕ) : volume K ≤ exp (3*K) := by
  have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  unfold volume
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he (exp_pos _).le) K)
    (exp_pos _).le).trans_eq
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

lemma Setting.small_level (t : Setting δ A K L) (hc : 1 ≤ C) :
    budget K δ (firstLevel δ) (secondLevel δ A L) C 0 ≤
      2*C*exp (5*K-A*L) := by
  have hk := t.number
  have hδ := t.pos
  have h₁ : secondLevel δ A L = 2*K*exp (-A*L) := by
    rw [secondLevel,div_eq_iff hδ.ne']
    linear_combination -2*exp (-A*L)*hk
  have h₂ : (K:ℝ) ≤ exp K := by linarith only [add_one_le_exp (K:ℝ)]
  calc
    _ = (2*C)*((K:ℝ)*K)*exp (-A*L)*volume K := by rw [budget,h₁]; ring
    _ ≤ (2*C)*(exp K*exp K)*exp (-A*L)*exp (3*K) := by
      have hv := volume_le K
      have hp : 0 ≤ volume K := by unfold volume; positivity
      gcongr
    _ = _ := by
      simp only [mul_assoc,← Real.exp_add]
      congr 3
      ring

lemma choose_setting (hc : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ A : ℝ) (K L : ℕ), Setting δ A K L ∧
      budget K δ (firstLevel δ) (secondLevel δ A L) C 0 < ε := by
  let A := 20000 + 2*C/ε
  have hA : 1 ≤ A := by
    unfold A
    linarith only [show 0 ≤ 2*C/ε by positivity]
  let L := ⌈40+16*exp A⌉₊
  have hL : 40+16*exp A ≤ L := Nat.le_ceil _
  have hl : (1:ℝ) ≤ L := by linarith only [hL,exp_pos A]
  let K := 4000*L
  have hk : (K:ℝ) = 4000*L := by simp [K]
  have hk' : (4000:ℝ) ≤ K := by linarith
  have hK : 1 ≤ K := by exact_mod_cast (show (1:ℝ) ≤ K by linarith)
  let δ := 2/(K:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have t : Setting δ A K L := by
    refine ⟨?_,hδ,mul_div_cancel₀ _ (by positivity),hK,?_,hA,hL⟩
    · exact (div_le_iff₀ (by positivity : (0:ℝ)<K)).mpr (by linarith only [hk'])
    · unfold δ
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      push_cast
      linarith only [hk]
  refine ⟨δ,A,K,L,t,(t.small_level hc).trans_lt ?_⟩
  have hh : 2*C/ε ≤ A*L-5*K := by
    have he : 2*C/ε ≤ 2*C/ε*L :=
      le_mul_of_one_le_right (by positivity) hl
    unfold A
    linarith only [he,hk]
  have hur : 2*C/ε < exp (A*L-5*K) :=
    by linarith only [hh,add_one_le_exp (A*L-5*K)]
  rw [← neg_sub, Real.exp_neg,← div_eq_mul_inv, div_lt_iff₀ (by positivity),mul_comm ε]
  exact (div_lt_iff₀ hε).mp hur

lemma choose_budget (hc : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ A : ℝ) (K L : ℕ) (η : ℝ), Setting δ A K L ∧ 0 < η ∧
      budget K δ (firstLevel δ) (secondLevel δ A L) C η ≤ ε := by
  obtain ⟨δ,A,K,L,t,h⟩ := choose_setting hc hε
  let f := fun y => budget K δ (firstLevel δ) (secondLevel δ A L) C y
  have hf : Continuous f := by unfold f budget; fun_prop
  have hh : ∀ᶠ y in nhdsWithin (0:ℝ) (Set.Ioi 0), f y < ε :=
    (hf.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually (gt_mem_nhds h)
  have hh' : ∀ᶠ y in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < y := self_mem_nhdsWithin
  obtain ⟨η,hη,he⟩ := (hh'.and hh).exists
  exact ⟨δ,A,K,L,η,t,hη,he.le⟩

/-- For tests with controlled progression errors the large factors
may all be removed, uniformly in a whole range of thresholds. -/
theorem transfer (hc : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (K : ℕ) (η : ℝ), 0 < δ ∧ δ ≤ 0.001 ∧ (K:ℝ)*δ = 2 ∧
    1 ≤ K ∧ 0 < η ∧
    ∀ a : ℝ, 0.35 ≤ a → a ≤ 0.6 →
    ∀ᶠ X : ℕ in atTop, ∀ (F : ℕ → ℂ) (G : ℕ → ℝ),
      Envelope X C F G → ‖total X F‖ ≤ η →
      spread X ⌊(X:ℝ)^(a+0.02)⌋₊ F ≤ η/log (X:ℝ) →
      ‖against X F - combined X ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(1-a)⌋₊ K F‖ ≤ ε := by
  obtain ⟨δ,A,K,L,η,t,hη,hb⟩ := choose_budget hc hε
  refine ⟨δ,K,η,t.pos,t.small,t.number,t.k,hη,?_⟩
  intro a ha ha'
  filter_upwards [t.ev_located hc,t.ev_sizes hc ha ha',ev_floor_log t.pos,ev_primeTail hc hη,
      ev_rounding ha' hη,ev_log (1/η)] with X h s hl ht hr hw
  intro F G hf hm hs
  obtain ⟨u,v,r⟩ := t.rule h.hx h.hz hl.2
  have hw' : 1/log (X:ℝ) ≤ η := by
    rw [div_le_iff₀ (log_pos h.hx),mul_comm]
    exact (div_le_iff₀ hη).mp hw
  have hμ : 0 ≤ firstLevel δ := div_nonneg (by norm_num) t.pos.le
  exact (reduction h s r hf).trans ((scaled_cost s t.pos hl.2 hμ _ hr hw' ht hm hs).trans hb)

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortDivisors -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

/-- For a fixed positive exponent the divisor count is bounded by a constant
times the corresponding power. Only a qualitative form is used. -/
theorem divisor_growth {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^t := by
  obtain ⟨m,hm⟩ := (ev_pow ht 2).exists_forall_of_atTop
  let B := max 1 (1/(log 2 * t))
  have hb : 1 ≤ B := le_max_left _ _
  have hp (p j : ℕ) (h : p.Prime) :
      (j:ℝ)+1 ≤ (if p < m then B else 1) * ((p:ℝ)^j)^t := by
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
    split
    · rw [rpow_def_of_pos (by positivity),log_pow]
      have hh : 0 < log 2 * t := mul_pos (log_pos (by norm_num)) ht
      have h₁ : 1 ≤ B * (log 2 * t) := (div_le_iff₀ hh).mp (le_max_right _ _)
      have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (log_le_log (by norm_num) h₂) ht.le) (by positivity : 0 ≤ B))
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (j * log (p:ℝ) * t)) (by positivity : 0 ≤ B))
      linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) j),hb]
    · rename_i hg
      rw [one_mul,← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity)]
      apply le_trans _ (pow_le_pow_left₀ (by norm_num) (hm p (not_lt.mp hg)) j)
      exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  refine ⟨B^m,one_le_pow₀ hb,?_⟩
  intro n hn
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  have hprod' : ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p = (n:ℝ) := by
    exact_mod_cast hprod
  rw [Nat.card_divisors (by omega : n ≠ 0),Nat.cast_prod]
  simp only [Nat.cast_succ]
  apply (Finset.prod_le_prod (fun _ _ => by positivity)
    (fun p hp' => hp p (n.factorization p) (Nat.prime_of_mem_primeFactors hp'))).trans
  rw [prod_mul_distrib,Real.finsetProd_rpow _ _ (by intros; positivity),hprod',← prod_filter,prod_const]
  have hc : (n.primeFactors.filter (· < m)).card ≤ m := by
    simpa using (card_le_card (show n.primeFactors.filter (· < m) ⊆ range m from
      fun i hi => mem_range.mpr (mem_filter.mp hi).2))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hc) (by positivity)

def ruler (X : ℕ) := (X:ℝ)^(0.001:ℝ)
def upto (X : ℕ) := ⌊(X:ℝ)^(0.62:ℝ)⌋₊

lemma ruler_pow (X j : ℕ) : (ruler X)^j = (X:ℝ)^(0.001*j:ℝ) :=
  pow_cast (by positivity) _

lemma ruler_full (X : ℕ) : ruler X ^ 1000 = (X:ℝ) := by
  rw [ruler_pow]
  norm_num

lemma ruler_level (X : ℕ) : (upto X:ℝ) ≤ ruler X ^ 620 := by
  rw [ruler_pow,show (0.001:ℝ)*((620:ℕ):ℝ) = 0.62 by norm_num]
  exact Nat.floor_le (by positivity)

lemma ruler_tau :
    ∀ᶠ X : ℕ in atTop, ∀ q ∈ Icc 1 (upto X), (q.divisors.card:ℝ) ≤ ruler X := by
  obtain ⟨C,hC,ht⟩ := divisor_growth (by norm_num : (0:ℝ)<0.001)
  filter_upwards [ev_smaller (by norm_num : (0.00062:ℝ)<0.001) C] with X hX
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
  refine (ht q h₁).trans (le_trans ?_ hX)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) q)
    ((Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^(0.62:ℝ))))
    (by norm_num : (0:ℝ) ≤ 0.001)
  rwa [← Real.rpow_mul (by positivity),show (0.62:ℝ)*0.001 = 0.00062 by norm_num] at hh

lemma harmonic_upper (n : ℕ) :
    (∑ j ∈ Icc 1 n, (j:ℝ)⁻¹) ≤ 1+log (n:ℝ) := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

structure Grid (X : ℕ) (s : ℝ) : Prop where
  large : 10000 ≤ s
  full : s^1000 = (X:ℝ)
  level : (upto X:ℝ) ≤ s^620
  harmonic : ∀ N : ℕ, (N:ℝ) ≤ X → (∑ i ∈ Icc 1 N, (i:ℝ)⁻¹) ≤ s
  tau : ∀ q ∈ Icc 1 (upto X), (q.divisors.card:ℝ) ≤ s
  base : 1 < (X:ℝ)
  logs : log (X:ℝ) ≤ s

lemma ev_grid : ∀ᶠ X : ℕ in atTop, Grid X (ruler X) := by
  filter_upwards [ev_pow (by norm_num : (0:ℝ)<0.001) 10000,
    ev_log_pow (by norm_num : (0:ℝ)<0.0005),
    ev_smaller (by norm_num : (0.0005:ℝ)<0.001) 2,
    ruler_tau,ev_pow_one,ev_log_pow (by norm_num : (0:ℝ)<0.001)]
    with X hs hw hh ht hX hh'
  refine ⟨hs,ruler_full X,ruler_level X,?_,ht,hX,hh'⟩
  intro N hn
  by_cases hN : N = 0
  · simpa [hN,ruler] using (by linarith only [hs] : (0:ℝ) ≤ (X:ℝ)^(0.001:ℝ))
  refine (harmonic_upper N).trans ?_
  have h₁ := (log_le_log (by positivity) hn).trans hw
  unfold ruler
  linarith only [h₁,hh,hs]

lemma Grid.one (g : Grid X s) : 1 ≤ s := by linarith [g.large]
lemma Grid.pos (g : Grid X s) : 0 < s := zero_lt_one.trans_le g.one

lemma Grid.low (g : Grid X s) (h : LocalRange X H u v e) : s^665 ≤ H := by
  have he : s = ruler X := by
    apply (pow_left_inj₀ g.pos.le (by unfold ruler; positivity) (by decide : 1000 ≠ 0)).mp
    rw [g.full,ruler_full]
  rw [he,ruler_pow,show (0.001:ℝ)*((665:ℕ):ℝ) = 0.665 by norm_num]
  exact h.lower

lemma Grid.high (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e) :
    (H:ℝ) ≤ s^667 := by
  have hs : s = ruler X := by
    apply (pow_left_inj₀ g.pos.le (by unfold ruler; positivity) (by decide : 1000 ≠ 0)).mp
    rw [g.full,ruler_full]
  rw [hs,ruler_pow]
  apply h.upper.trans
  apply Real.rpow_le_rpow_of_exponent_le g.base.le
  push_cast
  linarith

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortNear -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

variable {m r : ℕ} {f : ℕ → ℝ}

lemma Grid.step (g : Grid X s) {n : ℕ} (hn : 1 ≤ n) : 10000 ≤ s^n :=
  g.large.trans (le_self_pow₀ g.one (by omega))

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortIntervals -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

lemma Grid.fits (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e) :
    8*H ≤ X := by
  have hs := g.pos
  have hu : 8*(H:ℝ) ≤ X := by
    rw [← g.full,show 1000 = 333+667 by decide,pow_add]
    exact mul_le_mul (by linarith only [g.step (by decide : 1 ≤ 333)])
      (g.high h he) (by positivity) (by positivity)
  exact_mod_cast hu

lemma Grid.width (g : Grid X s) (h : LocalRange X H u v e) : 0 < (H:ℝ) :=
  (pow_pos g.pos 665).trans_le (g.low h)

lemma Grid.start (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    {n : ℕ} (hn : n ∈ Ioc u v) : X ≤ 2*n ∧ n ≤ 2*X := by
  have hh := g.fits h he
  have hl := h.left
  have hr := h.right
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  omega

lemma Grid.include (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e) :
    Ioc u v ⊆ sample X := by
  intro n hn
  have hx : 2 ≤ X := by exact_mod_cast g.base
  obtain ⟨h₁,h₂⟩ := g.start h he hn
  exact mem_Ioc.mpr ⟨by omega, h₂.trans (by rw [sq]; gcongr)⟩

lemma LocalRange.length (h : LocalRange X H u v e) : (v:ℝ)-u ≤ 8*H := by
  have hl := h.left
  have hr := h.right
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : v ≤ 8*H+u)

lemma LocalRange.card (h : LocalRange X H u v e) : ((Ioc u v).card:ℝ) = (v:ℝ)-u := by
  rw [Nat.card_Ioc,Nat.cast_sub h.order]

def progSeg (u v q : ℕ) := (Ioc u v).filter (q ∣ ·)
def steps (u v q : ℕ) := Ico (u/q+1) (v/q+1)

lemma map_seg {V : Type} [AddCommMonoid V] (f : ℕ → V) (hq : 1 ≤ q) :
    (∑ n ∈ progSeg u v q, f n) = ∑ i ∈ steps u v q, f (q*i) := by
  symm
  refine sum_bij (fun i _ => q*i) ?_ (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_left hq hij) ?_
    (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    rw [progSeg,mem_filter,mem_Ioc]
    rw [Nat.mul_comm]
    exact ⟨⟨(Nat.div_lt_iff_lt_mul hq).mp hl,(Nat.le_div_iff_mul_le hq).mp (by omega)⟩,
      dvd_mul_left _ _⟩
  · intro n hn
    obtain ⟨hi,t,rfl⟩ := mem_filter.mp hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    rw [Nat.mul_comm] at hl hr
    have hu := (Nat.div_lt_iff_lt_mul hq).mpr hl
    have hv := (Nat.le_div_iff_mul_le hq).mpr hr
    exact ⟨t,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩

lemma steps_card (u v q : ℕ) :
    (steps u v q).card = v/q-u/q := by
  rw [steps,Nat.card_Ico]
  omega

lemma progSeg_card (u v : ℕ) (hq : 1 ≤ q) :
    (progSeg u v q).card = (steps u v q).card := by
  simpa using (map_seg (u:=u) (v:=v) (fun _ => (1:ℕ)) hq)

lemma nat_mod_le (n : ℕ) (hq : 1 ≤ q) : (n:ℝ)/q ≤ (↑(n/q):ℝ)+1 := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n hq).le

lemma prog_diff (hu : u ≤ v) (hq : 1 ≤ q) :
    |((progSeg u v q).card:ℝ) - ((Ioc u v).card:ℝ)/q| ≤ 1 := by
  rw [progSeg_card _ _ hq,steps_card,Nat.card_Ioc,Nat.cast_sub (Nat.div_le_div_right hu),
    Nat.cast_sub hu,sub_div]
  apply abs_le.mpr
  constructor <;> linarith only [nat_mod_le u hq,nat_mod_le v hq,
    (Nat.cast_div_le (α:=ℝ) (m:=u) (n:=q)), (Nat.cast_div_le (α:=ℝ) (m:=v) (n:=q))]

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortSums -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

lemma local_sum {V : Type} [AddCommMonoid V] (hu : Ioc u v ⊆ sample X)
    (f : ℕ → V) :
    (∑ n ∈ sample X, if n ∈ Ioc u v then f n else 0) = ∑ n ∈ Ioc u v, f n := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hu]

lemma local_progression {V : Type} [AddCommMonoid V] (hu : Ioc u v ⊆ sample X)
    (f : ℕ → V) (q : ℕ) :
    (∑ n ∈ sample X with q ∣ n, if n ∈ Ioc u v then f n else 0) = ∑ n ∈ progSeg u v q, f n := by
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [mem_filter,progSeg]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu h.1,h.2⟩,h.1⟩⟩

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortNormTarget -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

def TestPrimes : Prop :=
  ∀ {e T ε : ℝ}, 0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
    ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v e →
      |β| ≤ T * H / X →
      let f := short X H u v ((p:ℝ)/q) β
      ‖against X f - total X f‖ ≤ ε

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortEnvelope -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

variable {C' : ℝ} {F' : ℕ → ℂ} {G' : ℕ → ℝ}

def constantOn (u v : ℕ) (a : ℝ) (n : ℕ) := if n ∈ Ioc u v then a else 0

lemma env_constant (hc : 0 ≤ C) (hu : u ≤ v) (hs : Ioc u v ⊆ sample X)
    (ha : 0 ≤ a) (hf : ∀ n, ‖F n‖ ≤ constantOn u v a n)
    (hb : ∀ n ∈ Ioc u v, (X:ℝ) ≤ C*n ∧ (n:ℝ) ≤ C*X)
    (hw : a ≤ C/(X:ℝ)^(0.65:ℝ)) (hl : ((Ioc u v).card:ℝ)*a ≤ C) :
    Envelope X C F (constantOn u v a) := by
  refine ⟨hf,?_,?_,?_,?_⟩
  · intro n hn
    exact hb n (by by_contra hh; exact hn (if_neg hh))
  · intro n
    unfold constantOn
    split
    · exact hw
    · positivity
  · unfold constantOn
    rw [local_sum hs (fun _ => a),sum_const,nsmul_eq_mul]
    exact hl
  · intro q hq
    unfold constantOn
    rw [local_sum hs (fun _ => a),local_progression hs (fun _ => a),
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      show ((Ioc u v).card:ℝ)*a/q = ((Ioc u v).card:ℝ)/q*a by ring,
      ← sub_mul,abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left ha (prog_diff hu hq)).trans hw

end Transfer
end Erdos470.Elementary
end
end

/- ## ProdSlow -/
section
/-
# Growth bookkeeping for sampled sums

All losses that need to be absorbed are bounded by every fixed positive
power of X. The following closure lemmas let us keep those losses explicit.
-/
open Real Filter
noncomputable section
namespace Erdos470.Elementary

theorem prod_nat_rpow_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun X : ℕ => (X:ℝ)^r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop

namespace ProdSlow

variable {f g : ℕ → ℝ}

end ProdSlow
end Erdos470.Elementary
end
end

/- ## ProdLocal -/
section
/-
# Geometry of the short interval

Transfer from additive coordinates to a sharp interval in log(n/X).
-/
open Finset Filter Real
noncomputable section
namespace Erdos470.Elementary.Transfer

def windowY (X H : ℕ) : ℝ := (X:ℝ) / H

structure ShortWindow (X H u v : ℕ) (e : ℝ) : Prop extends LocalRange X H u v e where
  xlarge : 2 ≤ X
  hpos : 0 < (H:ℝ)
  small : 8 * (H:ℝ) ≤ X
  ylo : (X:ℝ)^((1:ℝ)/3) ≤ windowY X H
  yhi : windowY X H ≤ (X:ℝ)^(0.335:ℝ)
  tiny : (H:ℝ) / X ≤ (X:ℝ)^(-(3*e))
  cubic : (H:ℝ)^3 / (X:ℝ)^2 ≤ (X:ℝ)^(-(3*e))

variable {X H u v n : ℕ} {e : ℝ}

theorem eventually_shortWindow (he : 0 < e) (he' : e ≤ 0.001) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v, LocalRange X H u v e → ShortWindow X H u v e := by
  filter_upwards [eventually_ge_atTop 2, (prod_nat_rpow_atTop
    (show (0:ℝ) < 1/3 by norm_num)).eventually (eventually_ge_atTop 8)] with X hX hx
  intro H u v h
  have hx₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hh : 0 < (H:ℝ) := (Real.rpow_pos_of_pos hx₀ _).trans_le h.lower
  have hy₁ : (X:ℝ)^((1:ℝ)/3) ≤ windowY X H := by
    rw [windowY, le_div_iff₀ hh]
    apply (mul_le_mul_of_nonneg_left h.upper (by positivity)).trans
    rw [← Real.rpow_add hx₀]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith : (1:ℝ)/3 + (2/3-e) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hy₂ : windowY X H ≤ (X:ℝ)^(0.335:ℝ) := by
    rw [windowY, div_le_iff₀ hh]
    apply le_trans _ (mul_le_mul_of_nonneg_left h.lower (by positivity))
    rw [← Real.rpow_add hx₀]
    norm_num
  have hs : 8 * (H:ℝ) ≤ X := (le_div_iff₀ hh).mp (hx.trans hy₁)
  refine ⟨h,hX,hh,hs,hy₁,hy₂,?_,?_⟩
  · apply (div_le_div_of_nonneg_right h.upper hx₀.le).trans
    rw [show (X:ℝ)^((2:ℝ)/3-e) / X = (X:ℝ)^((2:ℝ)/3-e-1) by
      rw [Real.rpow_sub hx₀ ((2:ℝ)/3-e) 1, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  · apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ hh.le h.upper 3) (by positivity)).trans_eq
    rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_natCast (X:ℝ) 2, ← Real.rpow_sub hx₀]
    congr 1
    push_cast
    ring

namespace ShortWindow

variable (h : ShortWindow X H u v e)
include h

end ShortWindow
end Erdos470.Elementary.Transfer
end
end

/- ## ProdNeutral -/
section
/-
# The untwisted short-interval normalization
-/
open Finset Real Filter PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer

variable {X H u v : ℕ} {e B C ε : ℝ}

private theorem norm_support (h : ShortWindow X H u v e) : Ioc u v ⊆ sample X := by
  intro n hn
  have hn' := mem_Ioc.mp hn
  have hX := h.xlarge
  have hh : 8 * H ≤ X := by exact_mod_cast h.small
  have hr := h.right
  have hsq : 2 * X ≤ X^2 := by nlinarith
  exact mem_Ioc.mpr ⟨by omega,by omega⟩

private theorem sum_short_support (h : ShortWindow X H u v e) (c β : ℝ) (w : ℕ → ℂ) :
    (∑ n ∈ sample X, w n * short X H u v c β n) =
      ∑ n ∈ Ioc u v, w n * (shortPhase X c β n / H) := by
  rw [← sum_subset (norm_support h) (fun n _ hn => by rw [short, if_neg hn, mul_zero])]
  exact sum_congr rfl fun _ hn => by rw [short, if_pos hn]

def primeDiff (X H n : ℕ) : ℂ :=
  ((if n.Prime then (log (X:ℝ):ℂ) else 0) - 1) / H

theorem short_discrepancy (h : ShortWindow X H u v e) (c β : ℝ) :
    against X (short X H u v c β) - total X (short X H u v c β) =
      ∑ n ∈ Ioc u v, primeDiff X H n * shortPhase X c β n := by
  let w (n : ℕ) := (if n.Prime then (log (X:ℝ):ℂ) else 0) - 1
  trans ∑ n ∈ sample X, w n * short X H u v c β n
  · rw [against,total,sum_filter,Finset.mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    unfold w
    split <;> ring
  · rw [sum_short_support h]
    exact sum_congr rfl fun _ _ => by unfold w primeDiff; ring

end Erdos470.Elementary.Transfer
end
end

/- ## PaddedWindow -/
section
/-
# Zero padding of a real sequence on an integer window

The ordinary correlation and the quadratic exponential sums below are
indexed by natural numbers. Padding them inside a sufficiently large
cyclic group makes the Fourier estimates applicable without wraparound.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

/-- The sequence vanishes outside the window. The difference bound
includes both endpoints. -/
structure Window (X H : ℕ) (g : ℕ → ℝ) (F L : ℝ) : Prop where
  sep : H < X
  nonneg : 0 ≤ F
  diff_nonneg : 0 ≤ L
  support : ∀ x, g x ≠ 0 → x ∈ Icc (X-H) (X+H)
  size : ∀ x, |g x| ≤ F
  step : ∀ x, |g (x+1) - g x| ≤ L

def quadWave (X H : ℕ) (g : ℕ → ℝ) (α β : ℝ) : ℂ :=
  ∑ n ∈ Icc (X-H) (X+H), (g n:ℂ) *
    phase (α * ((n:ℝ) - (↑(X-H):ℝ))^2 + β * ((n:ℝ) - (↑(X-H):ℝ)))

variable {N : ℕ} [NeZero N] {X H u v : ℕ} {g : ℕ → ℝ} {F L E : ℝ}

end PrimeReduction.Lattice
end
end

/- ## BlockCost -/
section
/-
# Numerical parameters for the finite bilinear estimate

These quantities depend only on the scales, sup and difference bounds,
and the size assumed for the normalized central quadratic sums.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

def logScale (X : ℕ) := 1 + Real.log (2*(X:ℝ)+2)

variable {N : ℕ} [NeZero N]

end PrimeReduction.Lattice
end
end

/- ## WindowBounds -/
section
/-
# Elementary variation bounds for the four-point product
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice

variable {X H m n a b u v : ℕ} {F L D : ℝ} {g : ℕ → ℝ}

theorem logScale_ge (X : ℕ) : 1 ≤ logScale X :=
  le_add_of_nonneg_right (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) X; linarith))

theorem logScale_pos (X : ℕ) : 0 < logScale X := zero_lt_one.trans_le (logScale_ge X)

theorem sum_reciprocals {r : ℕ} (hr : r ≤ 2*X+2) :
    ∑ i ∈ Icc 1 r, (i:ℝ)⁻¹ ≤ logScale X := by
  by_cases h : r = 0
  · simpa [h] using (logScale_pos X).le
  have h' : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [logScale]
  apply le_trans _ (add_le_add (le_refl 1)
    (Real.log_le_log h' (by exact_mod_cast hr : (r:ℝ) ≤ 2*(X:ℝ)+2)))
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log r

end PrimeReduction.Lattice
end
end

/- ## FejerKernel -/
section
/-
# Finite Fejér kernels on the lattice cells

A pointwise error bound for first-difference controlled functions on a
cyclic group. The kernel here has total mass N K before normalization.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

variable {N : ℕ} [NeZero N] {X K : ℕ} {P : ZMod N → ℂ} {V : ℝ}

theorem sum_injective_nat {ι : Type} {s : Finset ι} {t : Finset ℕ} {f : ℕ → ℝ}
    (φ : ι → ℕ) (hφ : ∀ r ∈ s, φ r ∈ t) (hi : Set.InjOn φ s)
    (hf : ∀ j ∈ t, 0 ≤ f j) : ∑ r ∈ s, f (φ r) ≤ ∑ j ∈ t, f j := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hφ) (fun j hj _ => hf j hj)

end PrimeReduction.Lattice
end
end

/- ## WeightedTarget -/
section
/-
# Interface for weighted Type II cancellation

T fixes a finite list of rational quadratic coefficients independently
of X. All linear frequencies in a fixed multiple of H/X are tested.
The normalizing factor log X belongs to each majorant, and the
dyadic cover costs one logarithm.
-/

open Finset
open PrimeReduction.Lattice
noncomputable section
namespace Erdos470.Elementary

def RationalWaves (X H T : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ T → ∀ p : ℤ, p.natAbs ≤ T →
    ∀ β : ℝ, |β| ≤ T*(H:ℝ)/X →
      ‖quadWave X H g ((p:ℝ)/(2*q*X)) β‖ ≤ (H:ℝ)/T

end Erdos470.Elementary
end
end

/- ## SmoothTarget -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Lattice

def onScale (X H : ℕ) (e : ℝ) :=
  (X:ℝ)^((2:ℝ)/3-e) ≤ H ∧ (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e/2)

def rescale (H : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℂ := (g n : ℂ) / H

def SmallBilinear : Prop :=
  ∀ {δ ε : ℝ} {K : ℕ}, 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → 0 < ε →
  ∃ (e : ℝ) (T : ℕ), 0 < e ∧ e ≤ 0.001 ∧ 1 ≤ T ∧
    ∀ᶠ X : ℕ in atTop, ∀ (H : ℕ) (g : ℕ → ℝ) (L : ℝ),
      onScale X H e → Window X (3*H) g 192 L → L ≤ 10^8*(H:ℝ)/X →
      RationalWaves X (3*H) T g →
      ∀ k < K, log (X:ℝ) *
        ‖multilinear ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.64:ℝ)⌋₊ (k+1) (rescale H g)‖ ≤ ε

end Transfer
end Erdos470.Elementary
end
end

/- ## Bridge -/
section
/-
# A reduction of Erdős problem 470 to a local assertion about primes

This file uses the primitive predicate in the statement of Erdős 470
and the definitions of weirdness and divisors from Mathlib. It does
not import a file containing an open theorem. The premise on primes
is explicit and unproved here. See Sections 2 to 6 of the manuscript.
-/

namespace Erdos470

end Erdos470

namespace PrimitiveWeird

end PrimitiveWeird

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

end Phase

end Erdos470
end

/- ## Variance -/
section
/-
# The finite variance identity and Erdos 470(ii)

Use real weights on [0,A]. A center y tests primes in [y-A,y].
The weight g in the prime reduction is the adjoint average of the
centered local prime counts. This file does not assume a prime count
in an individual short interval.
-/
open Finset
noncomputable section
namespace Erdos470.Smoothing

def outer (X H : ℕ) := Icc (X - 3*H) (X + 3*H)
def centers (X H : ℕ) := Icc (X - 2*H) (X + 2*H)

structure Kernel (A : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ i ∈ range (A+1), 0 ≤ w i
  bound : ∀ i ∈ range (A+1), w i ≤ 3 / ((A:ℝ)+1)
  total : ∑ i ∈ range (A+1), w i = 1

def entry (A : ℕ) (w : ℕ → ℝ) (y n : ℕ) :=
  ∑ i ∈ range (A+1), if n+i=y then w i else 0

def fluct (X H A : ℕ) (w : ℕ → ℝ) (y : ℕ) :=
  Real.log (X:ℝ) * (∑ n ∈ outer X H with Nat.Prime n, entry A w y n) - 1

def test (X H A : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑ y ∈ centers X H, fluct X H A w y * entry A w y n

variable {A X H y n : ℕ} {w : ℕ → ℝ}

theorem entry_nonneg (hw : Kernel A w) (y n : ℕ) :
    0 ≤ entry A w y n := by
  unfold entry
  apply sum_nonneg
  intro i hi
  split
  · exact hw.nonneg i hi
  · exact le_rfl

theorem entry_support (h : entry A w y n ≠ 0) : n ≤ y ∧ y ≤ n + A := by
  by_contra he
  apply h
  unfold entry
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  rw [if_neg (show n+i ≠ y by omega)]

theorem entry_bound (hw : Kernel A w) (y n : ℕ) :
    entry A w y n ≤ 3 / ((A:ℝ)+1) := by
  by_cases h : entry A w y n = 0
  · rw [h]
    positivity
  have hs := entry_support h
  have hj : y-n ∈ range (A+1) := mem_range.mpr (by omega)
  unfold entry
  rw [sum_eq_single_of_mem (y-n) hj]
  · rw [if_pos (show n+(y-n)=y by omega)]
    exact hw.bound _ hj
  · intro i _ hne
    rw [if_neg (show n+i ≠ y by omega)]

theorem col_le (hw : Kernel A w) (X H n : ℕ) :
    ∑ y ∈ centers X H, entry A w y n ≤ 1 := by
  unfold entry
  rw [sum_comm, ← hw.total]
  apply sum_le_sum
  intro i hi
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact hw.nonneg i hi

theorem row_eq (hw : Kernel A w) (hy : y ∈ centers X H)
    (ha : A ≤ H) (hx : 3*H ≤ X) :
    ∑ n ∈ outer X H, entry A w y n = 1 := by
  simp only [centers, mem_Icc] at hy
  unfold entry
  rw [sum_comm, ← hw.total]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hn : y-i ∈ outer X H := mem_Icc.mpr (by omega)
  rw [sum_eq_single_of_mem (y-i) hn]
  · rw [if_pos (show y-i+i=y by omega)]
  · intro n _ hne
    rw [if_neg (show n+i ≠ y by omega)]

structure Scale (X H A : ℕ) : Prop where
  pos : 1 < (X:ℝ)
  width : A ≤ H
  large : 3*H ≤ X
  lower : ⌊(X:ℝ) ^ (1/16 : ℝ)⌋₊ + (A+1) + 2*H ≤ X
  length : (X:ℝ) ^ (1/4 : ℝ) ≤ ((A+1:ℕ):ℝ)

theorem fluct_bound (hw : Kernel A w) (hs : Scale X H A) (hy : y ∈ centers X H) :
    |fluct X H A w y| ≤ 192 := by
  have hxy := hs.lower
  have ha := hs.width
  have he := (show X-2*H ≤ y ∧ y ≤ X+2*H from mem_Icc.mp hy)
  have hpos := Real.log_pos hs.pos
  let x := y-(A+1)
  let P := (Ioc x (x+(A+1))).filter Nat.Prime
  have hc : (P.card : ℝ) ≤ 64 * ((A+1:ℕ):ℝ) / Real.log (X:ℝ) :=
    UpperSieve.prime_card_at_scale hs.pos (by dsimp [x]; omega) hs.length
  have hj : P ⊆ (outer X H).filter Nat.Prime := by
    intro p hp
    obtain ⟨ht,hp'⟩ := mem_filter.mp hp
    have hm := mem_Ioc.mp ht
    dsimp [x] at hm
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), hp'⟩
  have hu : ∑ p ∈ P, entry A w y p =
      ∑ p ∈ outer X H with Nat.Prime p, entry A w y p := by
    apply sum_subset hj
    intro p hp hc'
    by_contra hn
    have hr := entry_support hn
    apply hc'
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by dsimp [x]; omega), (mem_filter.mp hp).2⟩
  unfold fluct
  rw [← hu]
  have hl : 0 ≤ ∑ p ∈ P, entry A w y p :=
    sum_nonneg fun _ _ => entry_nonneg hw _ _
  have hh : Real.log (X:ℝ) * (∑ p ∈ P, entry A w y p) ≤ 192 := by
    calc
      _ ≤ Real.log (X:ℝ) * (∑ _p ∈ P, 3 / ((A:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => entry_bound hw _ _) hpos.le
      _ = Real.log (X:ℝ) * ((P.card:ℝ) * (3 / ((A:ℝ)+1))) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.log (X:ℝ) * ((64 * ((A+1:ℕ):ℝ) / Real.log (X:ℝ)) * (3 / ((A:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) hpos.le
      _ = 192 := by
        push_cast
        field_simp
        ring
  rw [abs_le]
  have hl' := mul_nonneg hpos.le hl
  constructor <;> linarith only [hl',hh]

theorem test_bound (hw : Kernel A w) (hs : Scale X H A) (n : ℕ) :
    |test X H A w n| ≤ 192 := by
  unfold test
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y ∈ centers X H, (192:ℝ)*entry A w y n := by
      apply sum_le_sum
      intro y hy
      rw [abs_mul, abs_of_nonneg (entry_nonneg hw y n)]
      exact mul_le_mul_of_nonneg_right (fluct_bound hw hs hy) (entry_nonneg hw y n)
    _ ≤ 192 := by
      rw [← mul_sum]
      linarith only [col_le hw X H n]

theorem mean_identity (hw : Kernel A w) (hs : Scale X H A) :
    ∑ n ∈ outer X H, test X H A w n = ∑ y ∈ centers X H, fluct X H A w y := by
  unfold test
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [← mul_sum, row_eq hw hy hs.width hs.large, mul_one]

theorem variance (hw : Kernel A w) (hs : Scale X H A) :
    ∑ y ∈ centers X H, (fluct X H A w y)^2 =
      Real.log (X:ℝ) * (∑ p ∈ outer X H with Nat.Prime p, test X H A w p) -
      ∑ n ∈ outer X H, test X H A w n := by
  rw [mean_identity hw hs]
  unfold test
  rw [sum_comm (s := (outer X H).filter Nat.Prime), mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum]
  unfold fluct
  ring

theorem bad_bound (h : 5000 * (∑ y ∈ centers X H, (fluct X H A w y)^2) ≤ (H:ℝ)) :
    ∃ B : Finset ℕ, 5000 * B.card ≤ H ∧
      ∀ y, X ≤ y + 2*H → y ≤ X + 2*H → y ∉ B → NearPrime A y := by
  classical
  let B := (centers X H).filter (fun y => ¬NearPrime A y)
  refine ⟨B, ?_, ?_⟩
  · have miss : ∀ y ∈ B, fluct X H A w y = -1 := by
      intro y hy
      have hz : (∑ n ∈ outer X H with Nat.Prime n, entry A w y n) = 0 := by
        apply sum_eq_zero
        intro n hn
        by_contra hh
        obtain ⟨hn₁,hn₂⟩ := entry_support hh
        exact (mem_filter.mp hy).2 ⟨n, (mem_filter.mp hn).2, hn₁, hn₂⟩
      simp [fluct,hz]
    have hc : (B.card:ℝ) ≤ ∑ y ∈ centers X H, (fluct X H A w y)^2 := by
      calc
        _ = ∑ _y ∈ B, (1:ℝ) := by simp
        _ = ∑ y ∈ B, (fluct X H A w y)^2 := by
          exact sum_congr rfl (fun y hy => by rw [miss y hy]; norm_num)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hb : 5000 * (B.card:ℝ) ≤ (H:ℝ) := by linarith only [h,hc]
    exact_mod_cast hb
  · intro y hy h' hB
    by_contra hn
    exact hB (mem_filter.mpr ⟨mem_Icc.mpr (by omega), hn⟩)

/-- Equal weights on pairs of shifts, added together. -/
def triangle (B i : ℕ) : ℝ :=
  (∑ j ∈ range B, ∑ k ∈ range B, if i = j+k then (1:ℝ) else 0) / ((B:ℝ)*B)

theorem triangle_kernel {B : ℕ}
    (hb : 0 < B) (ha : 2*B ≤ A+2) (hb' : A+1 ≤ 3*B) :
    Kernel A (triangle B) := by
  have hb0 : (0:ℝ) < B := by exact_mod_cast hb
  constructor
  · intro i _
    unfold triangle
    apply div_nonneg _ (mul_pos hb0 hb0).le
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro k _
    split <;> norm_num
  · intro i _
    have he : ∀ j : ℕ, (∑ k ∈ range B, if i = j+k then (1:ℝ) else 0) ≤ 1 := by
      intro j
      calc
        _ ≤ ∑ k ∈ range B, if i-j=k then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro k _
          split_ifs <;> norm_num
          omega
        _ ≤ 1 := by rw [sum_ite_eq]; split <;> norm_num
    unfold triangle
    apply le_trans (div_le_div_of_nonneg_right
      (sum_le_sum (s := range B) (fun j _ => he j)) (mul_pos hb0 hb0).le)
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    rw [div_le_div_iff₀ (mul_pos hb0 hb0) (by positivity)]
    have hh : (A:ℝ)+1 ≤ 3*(B:ℝ) := by exact_mod_cast hb'
    nlinarith only [mul_le_mul_of_nonneg_left hh hb0.le]
  · unfold triangle
    rw [← sum_div, sum_comm]
    have h : (∑ j ∈ range B, ∑ i ∈ range (A+1), ∑ k ∈ range B,
        if i = j+k then (1:ℝ) else 0) = ∑ _j ∈ range B, ∑ _k ∈ range B, (1:ℝ) := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [sum_ite_eq',if_pos (mem_range.mpr (by omega))]
    rw [h]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact div_self (mul_pos hb0 hb0).ne'

end Erdos470.Smoothing
end
end

/- ## VarianceTarget -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open Erdos470.Smoothing

def width (X H : ℕ) := X/(1000*H)
def radius (X H : ℕ) := (width X H+2)/2

def LocalVariance : Prop :=
  ∃ e : ℝ, 0 < e ∧ e ≤ 0.001 ∧
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, onScale X H e →
      100000*(∑ y ∈ centers X H,
        (fluct X H (width X H) (triangle (radius X H)) y)^2) ≤ (H:ℝ)

end Transfer
end Erdos470.Elementary
end
end

/- ## TypeI -/
section
open Finset PrimeReduction PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Smoothing

/- # Fourier reduction of the finite progression sum -/

def wave (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, (f n:ℂ) * phase (t * n)

theorem phase_nat_mul (n : ℕ) (t : ℝ) :
    phase ((n:ℝ)*t) = phase t ^ n := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

@[simp] theorem phase_nat (n : ℕ) : phase (n:ℝ) = 1 := by
  rw [← mul_one (n:ℝ), phase_nat_mul]
  simp [phase, Complex.exp_two_pi_mul_I]

theorem wave_reflect (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) :
    wave s f (1-t) = conj (wave s f t) := by
  rw [wave, wave, map_sum]
  apply sum_congr rfl
  intro n _
  rw [sub_mul, one_mul, phase_sub, phase_nat, one_mul, map_mul, Complex.conj_ofReal]

theorem phase_range (q n : ℕ) (hq : 0 < q) :
    (∑ j ∈ range q, phase ((j:ℝ)/q*n)) = if q ∣ n then (q:ℂ) else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have ht : phase ((n:ℝ)/q) = 1 ↔ q ∣ n := by
    rw [← stdAddChar_nat, ← (ZMod.stdAddChar (N := q)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, ZMod.natCast_eq_zero_iff]
  have hpow : phase ((n:ℝ)/q)^q = 1 := by
    rw [← phase_nat_mul, mul_div_cancel₀ _ hq', phase_nat]
  have he : ∀ j : ℕ, phase ((j:ℝ)/q*n) = phase ((n:ℝ)/q)^j := by
    intro j
    rw [← phase_nat_mul]
    congr 1
    ring
  simp_rw [he]
  split
  · rename_i hd
    simp [ht.mpr hd]
  · rename_i hd
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr (mt ht.mp hd))
    rw [geom_sum_mul, hpow, sub_self]

theorem progression_fourier (s : Finset ℕ) (f : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    (∑ j ∈ range q, wave s f ((j:ℝ)/q)) =
       (q:ℂ) * ((∑ n ∈ s with q ∣ n, f n : ℝ):ℂ) := by
  simp only [wave]
  rw [sum_comm, sum_filter, Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, phase_range q n hq]
  split <;> simp [mul_comm]

variable {s : Finset ℕ} {f : ℕ → ℝ} {E C T : ℝ}

end Erdos470.Smoothing
end
end

/- ## KernelWave -/
section
open Finset PrimeReduction PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Smoothing

/- # Finite smoothing and Fourier decay for Type I -/
variable {X H A B y : ℕ} {w : ℕ → ℝ} {T E : ℝ}

theorem row_wave (hs : Scale X H A) (hy : y ∈ centers X H) (t : ℝ) :
    wave (outer X H) (entry A w y) t =
      phase (t*y) * wave (range (A+1)) w (-t) := by
  have hx := hs.large
  have ha := hs.width
  simp only [centers, mem_Icc] at hy
  simp only [wave, entry, Complex.ofReal_sum, sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hn : y-i ∈ outer X H := mem_Icc.mpr (by omega)
  rw [sum_eq_single_of_mem (y-i) hn]
  · rw [if_pos (show y-i+i=y by omega), Nat.cast_sub (show i ≤ y by omega),
      show t*((y:ℝ)-i) = t*y+(-t)*i by ring, phase_add]
    ring
  · intro n _ hne
    rw [if_neg (show n+i ≠ y by omega), Complex.ofReal_zero, zero_mul]

theorem test_wave (hs : Scale X H A) (t : ℝ) :
    wave (outer X H) (test X H A w) t =
    wave (centers X H) (fluct X H A w) t * wave (range (A+1)) w (-t) := by
  simp only [wave, test, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  simp_rw [Complex.ofReal_mul, mul_assoc]
  rw [← mul_sum]
  have he := row_wave (w := w) hs hy t
  unfold wave at he
  rw [he]

def box (B : ℕ) (t : ℝ) := ∑ j ∈ range B, phase (t*j)

theorem box_bound (B : ℕ) {t : ℝ} (ht : |t| ≤ 1/2) :
    ‖box B t‖ * |t| ≤ 1 := by
  have he : box B t * (phase t - 1) = phase (B*t) - 1 := by
    unfold box
    simp_rw [mul_comm t (_:ℝ), phase_nat_mul]
    exact geom_sum_mul _ _
  have he' : ‖box B t‖ * ‖phase t - 1‖ ≤ 2 := by
    rw [← norm_mul, he]
    have bound := norm_sub_le (phase (B*t)) 1
    norm_num [norm_phase] at bound
    exact bound
  nlinarith only [he', mul_le_mul_of_nonneg_left (le_norm_phase_sub_one ht)
    (norm_nonneg (box B t))]

theorem triangle_wave (ha : 2*B ≤ A+2) (t : ℝ) :
    wave (range (A+1)) (triangle B) t =
      box B t ^ 2 / ((B:ℂ)*B) := by
  have hid : (∑ i ∈ range (A+1),
      (∑ j ∈ range B, ∑ k ∈ range B, (if i=j+k then (1:ℂ) else 0)) * phase (t*i)) =
      box B t ^ 2 := by
    unfold box
    simp only [sum_mul]
    rw [sum_comm, sq, sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hj hk
    have hi : j+k ∈ range (A+1) := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem (j+k) hi]
    · simp only [ite_true, one_mul, Nat.cast_add,mul_add,phase_add]
    · intro i _ hne
      simp [hne]
  unfold wave triangle
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    apply_ite Complex.ofReal, Complex.ofReal_one,Complex.ofReal_zero, div_mul_eq_mul_div]
  rw [← sum_div,hid]

theorem triangle_decay (ha : 2*B ≤ A+2) (_hb : 0 < B) {t : ℝ}
    (ht : |t| ≤ 1/2) :
    ‖wave (range (A+1)) (triangle B) t‖ * t^2 ≤ 1/((B:ℝ)^2) := by
  have h := box_bound B ht
  have h' := pow_le_pow_left₀ (mul_nonneg (norm_nonneg (box B t)) (abs_nonneg t)) h 2
  rw [mul_pow,sq_abs,one_pow] at h'
  rw [triangle_wave ha, norm_div,norm_pow,norm_mul,Complex.norm_natCast,
    div_mul_eq_mul_div, ← sq]
  exact div_le_div_of_nonneg_right h' (sq_nonneg _)

def primeError (X n : ℕ) : ℝ :=
  (if n.Prime then Real.log (X:ℝ) else 0) - 1

def shifted (X H i : ℕ) := (outer X H).filter (fun n => n+i ∈ centers X H)

theorem shifted_eq (hs : Scale X H A) {i : ℕ} (hi : i ∈ range (A+1)) :
    shifted X H i = Icc (X-2*H-i) (X+2*H-i) := by
  have hx := hs.large
  have ha := hs.width
  rw [mem_range] at hi
  ext n
  simp only [shifted, outer, centers, mem_filter, mem_Icc]
  omega

def pairing (s : Finset ℕ) (f : ℕ → ℝ) (a : ℕ → ℂ) :=
  ∑ n ∈ s, (f n:ℂ) * a n

theorem fluct_as_sum (hw : Kernel A w) (hs : Scale X H A) (hy : y ∈ centers X H) :
    fluct X H A w y = ∑ n ∈ outer X H, primeError X n * entry A w y n := by
  unfold fluct primeError
  simp_rw [sub_mul, one_mul]
  rw [sum_sub_distrib, row_eq hw hy hs.width hs.large, sum_filter, mul_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  split <;> simp

theorem fluct_pair (hw : Kernel A w) (hs : Scale X H A) (a : ℕ → ℂ) :
    pairing (centers X H) (fluct X H A w) a =
    ∑ i ∈ range (A+1), (w i:ℂ) * pairing (shifted X H i) (primeError X) (fun n => a (n+i)) := by
  unfold pairing shifted
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm (s := range (A+1))]
  have hrepr : (∑ y ∈ centers X H, (fluct X H A w y:ℂ)*a y) =
      ∑ y ∈ centers X H, ∑ n ∈ outer X H, ∑ i ∈ range (A+1),
        (primeError X n:ℂ) * (if n+i=y then (w i:ℂ) else 0) * a y := by
    apply sum_congr rfl
    intro y hy
    rw [fluct_as_sum hw hs hy]
    simp only [entry,Complex.ofReal_sum, Complex.ofReal_mul,apply_ite Complex.ofReal,
      Complex.ofReal_zero, sum_mul, mul_sum]
  rw [hrepr,sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hm : n+i ∈ centers X H
  · rw [sum_eq_single_of_mem (n+i) hm]
    · rw [if_pos rfl, if_pos hm]
      ring
    · intro z _ hz
      rw [if_neg (Ne.symm hz),mul_zero,zero_mul]
  · rw [if_neg hm,mul_zero]
    apply sum_eq_zero
    intro y hy
    have he : n+i ≠ y := by rintro rfl; contradiction
    rw [if_neg he,mul_zero,zero_mul]

theorem test_pair (hs : Scale X H A) (a : ℕ → ℂ) :
    pairing (outer X H) (test X H A w) a =
    ∑ j ∈ range (A+1), (w j:ℂ) * pairing (centers X H) (fluct X H A w) (fun y => a (y-j)) := by
  unfold pairing test
  have ha := hs.width
  have hx := hs.large
  simp only [entry,Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_zero, sum_mul, mul_sum]
  rw [sum_comm,sum_comm (s := range (A+1))]
  apply sum_congr rfl
  intro y hy
  simp only [centers,mem_Icc] at hy
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hn : y-j ∈ outer X H := mem_Icc.mpr (by omega)
  rw [sum_eq_single_of_mem (y-j) hn]
  · rw [if_pos (show y-j+j=y by omega)]
    ring
  · intro n _ hne
    rw [if_neg (show n+j ≠ y by omega),mul_zero,zero_mul]

theorem Kernel.average (hw : Kernel A w) {Z : ℕ → ℂ}
    (hz : ∀ j ∈ range (A+1), ‖Z j‖ ≤ E) :
    ‖∑ j ∈ range (A+1), (w j:ℂ) * Z j‖ ≤ E := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (A+1), w j * E := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (hw.nonneg j hj)]
      exact mul_le_mul_of_nonneg_left (hz j hj) (hw.nonneg j hj)
    _ = _ := by rw [← sum_mul, hw.total, one_mul]

theorem test_pair_bound (hw : Kernel A w) (hs : Scale X H A) {a : ℕ → ℂ}
    (hz : ∀ i ∈ range (A+1), ∀ j ∈ range (A+1),
        ‖pairing (shifted X H i) (primeError X) (fun n => a (n+i-j))‖ ≤ E) :
    ‖pairing (outer X H) (test X H A w) a‖ ≤ E := by
  rw [test_pair hs]
  apply hw.average
  intro j hj
  rw [fluct_pair hw hs]
  apply hw.average
  intro i hi
  exact hz i hi j hj

def quadratic (c : ℕ) (α β : ℝ) (n : ℕ) :=
  phase (α*((n:ℝ)-c)^2 + β*((n:ℝ)-c))

variable {P Q α β : ℝ} {c : ℕ}

end Erdos470.Smoothing
end
end

/- ## WaveLink -/
section
open Finset PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Smoothing

/- # The fixed window for the bilinear estimate -/

variable {X H A B n : ℕ} {w : ℕ → ℝ} {P Q E : ℝ}

def masked (X H A : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ∈ centers X H then fluct X H A w n else 0

theorem masked_bound (hw : Kernel A w) (hs : Scale X H A) (n : ℕ) :
    |masked X H A w n| ≤ 192 := by
  unfold masked
  split
  · exact fluct_bound hw hs ‹_›
  · norm_num

theorem test_shift (X H A : ℕ) (w : ℕ → ℝ) (n : ℕ) :
    test X H A w n = ∑ i ∈ range (A+1), w i * masked X H A w (n+i) := by
  simp only [test,entry,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold masked
  by_cases hy : n+i ∈ centers X H
  · rw [sum_eq_single_of_mem (n+i) hy,if_pos rfl,if_pos hy,mul_comm]
    intro y _ hne
    rw [if_neg (Ne.symm hne),mul_zero]
  · rw [if_neg hy,mul_zero]
    apply sum_eq_zero
    intro y h
    rw [if_neg (show n+i ≠ y by rintro rfl; contradiction),mul_zero]

theorem test_support (hs : Scale X H A) (hn : test X H A w n ≠ 0) :
    n ∈ outer X H := by
  have hx := hs.large
  have ha := hs.width
  by_contra h
  apply hn
  unfold test
  refine sum_eq_zero fun y hy => mul_eq_zero_of_right _ ?_
  by_contra he
  have ⟨hny,hyn⟩ := entry_support he
  simp only [outer,centers,mem_Icc] at h hy
  omega

theorem test_triangle (hA : 2*B ≤ A+2) (n : ℕ) :
    test X H A (triangle B) n =
    (∑ j ∈ range B, ∑ k ∈ range B, masked X H A (triangle B) (n+j+k)) /
      ((B:ℝ)*B) := by
  let F := masked X H A (triangle B)
  rw [test_shift]
  change (∑ i ∈ range (A+1), triangle B i * F (n+i)) = _
  unfold triangle
  simp only [div_mul_eq_mul_div, ← sum_div,sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hj hk
  have hi : j+k ∈ range (A+1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem (j+k) hi]
  · rw [if_pos rfl,one_mul,add_assoc]
    rfl
  · intro i _ hne
    rw [if_neg hne,zero_mul]

theorem box_diff (F : ℕ → ℝ) (B n j : ℕ) :
    (∑ k ∈ range B, F (n+1+j+k)) - (∑ k ∈ range B, F (n+j+k)) =
        F (n+j+B) - F (n+j) := by
  rw [← sum_sub_distrib]
  have hh := sum_range_sub (fun k => F (n+j+k)) B
  simpa only [Nat.add_zero,show ∀ k, n+j+(k+1)=n+1+j+k from fun k => by omega] using hh

theorem test_diff (hs : Scale X H A) (hb : 0 < B) (ha : 2*B ≤ A+2)
    (ha' : A+1 ≤ 3*B) (n : ℕ) :
    |test X H A (triangle B) (n+1) - test X H A (triangle B) n| ≤ 384/(B:ℝ) := by
  have hw := triangle_kernel hb ha ha'
  have hh := masked_bound hw hs
  rw [test_triangle ha, test_triangle ha, ← sub_div, ← sum_sub_distrib]
  simp_rw [box_diff]
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < B*(B:ℝ))]
  let F := masked X H A (triangle B)
  calc
    _ ≤ (∑ j ∈ range B, |F (n+j+B) - F (n+j)|) / ((B:ℝ)*B) :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (∑ _j ∈ range B, (384:ℝ)) / ((B:ℝ)*B) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro j _
      exact (abs_sub _ _).trans ((add_le_add (hh (n+j+B)) (hh (n+j))).trans (by norm_num))
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      field_simp

theorem test_window (hs : Scale X H A) (hx : 3*H < X)
    (hb : 0 < B) (ha : 2*B ≤ A+2) (ha' : A+1 ≤ 3*B) :
    Window X (3*H) (test X H A (triangle B)) 192 (384/(B:ℝ)) := by
  exact ⟨hx,by norm_num,by positivity,fun _ h => test_support hs h,
    test_bound (triangle_kernel hb ha ha') hs, test_diff hs hb ha ha'⟩

end Erdos470.Smoothing
end
end

/- ## SmoothRange -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

open Erdos470.Smoothing PrimeReduction.Lattice

variable {A B U : ℕ}

/-- Parameters for the triangular average on the narrow intervals. -/
structure SmoothingRange (X H A B : ℕ) (e : ℝ) : Prop where
  eps : 0 < e
  scale : Scale X H A
  span : LocalRange X H (X-3*H-1) (X+3*H) (e/2)
  room : 8*H ≤ X
  length : 0 < H
  start : (X:ℝ)^(0.33:ℝ) ≤ B
  pos : 0 < B
  two : 2*B ≤ A+2
  three : A+1 ≤ 3*B
  rate : 384/(B:ℝ) ≤ 10^8*(H:ℝ)/X

def smooth (X H A B : ℕ) := test X H A (triangle B)

lemma SmoothingRange.kernel (h : SmoothingRange X H A B e) :
    Kernel A (triangle B) := triangle_kernel h.pos h.two h.three

lemma SmoothingRange.window (h : SmoothingRange X H A B e) :
    Window X (3*H) (smooth X H A B) 192 (384/B) :=
  test_window h.scale (by have := h.length; have := h.room; omega) h.pos h.two h.three

lemma Grid.prepare (g : Grid X s) (h : onScale X H e) (_he : 0 < e) (he' : e ≤ 0.001) :
    LocalRange X H (X-3*H-1) (X+3*H) (e/2) := by
  have h₁ : (X:ℝ)^(0.665:ℝ) ≤ H :=
    (rpow_le_rpow_of_exponent_le g.base.le (show (0.665:ℝ)≤2/3-e by linarith)).trans h.1
  have h₂ : 1 ≤ H := by
    exact_mod_cast (one_le_rpow g.base.le (by norm_num : (0:ℝ) ≤ 0.665)).trans h₁
  exact ⟨h₁,h.2,by omega,by omega,by omega⟩

lemma Grid.core_width (g : Grid X s) (h : LocalRange X H u v e) :
    Transfer.width X H ≤ H := by
  have hx := g.base
  have hh : (X:ℝ)^((1:ℝ)/2) ≤ H :=
    (rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1:ℝ)/2 ≤ 0.665)).trans h.lower
  have hsq := pow_le_pow_left₀ (by positivity) hh 2
  rw [← rpow_mul_natCast (by positivity),show ((1:ℝ)/2)*((2:ℕ):ℝ) = 1 by norm_num,
    rpow_one] at hsq
  have h₂ : X ≤ H*H := by simpa [pow_two] using (show X ≤ H^2 by exact_mod_cast hsq)
  have hp : 0 < H := by exact_mod_cast g.width h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000*H by positivity)
  apply (Nat.mul_div_le X (1000*H)).trans
  rw [mul_assoc]
  omega

lemma Grid.base_width (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e) :
    (X:ℝ)^(0.33:ℝ) ≤ radius X H ∧
    384/(radius X H:ℝ) ≤ 10^8*(H:ℝ)/X := by
  let B := radius X H
  have hx := g.base
  have hw := g.width h
  have hs := g.pos
  have hh : 0 < H := by exact_mod_cast hw
  have hb : 0 < B := by unfold B radius; omega
  have hupper : (X:ℝ) ≤ 3000*H*B := by
    have hd : X < 1000*H*(Transfer.width X H + 1) := Nat.lt_mul_div_succ X (by positivity)
    have h₂ : Transfer.width X H+1 ≤ 3*B := by unfold B radius; omega
    have h₃ := hd.le.trans (Nat.mul_le_mul_left (1000*H) h₂)
    rw [show 1000*H*(3*B) = 3000*H*B by ring] at h₃
    exact_mod_cast h₃
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3000*H by positivity)
    apply le_trans _ hupper
    have hr : s = ruler X := by
      apply (pow_left_inj₀ hs.le (by unfold ruler; positivity) (by decide : 1000 ≠ 0)).mp
      rw [g.full,ruler_full]
    rw [show (X:ℝ)^(0.33:ℝ) = s^330 by rw [hr,ruler_pow]; norm_num,← g.full,
      show 1000 = 3+667+330 by decide,pow_add,pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (by linarith only [g.step (by decide : 1 ≤ 3)]) (g.high h he)
      (by positivity) (by positivity)) (by positivity)
  · change 384/(B:ℝ) ≤ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hupper,Nat.cast_nonneg (α:=ℝ) X]

theorem smoothing_range (g : Grid X s) (h : onScale X H e) (he : 0 < e) (he' : e ≤ 0.001) :
    SmoothingRange X H (width X H) (radius X H) e := by
  have hr := g.prepare h he he'
  have he₂ := (half_pos he).le
  have hh := g.fits hr he₂
  have hw := g.core_width hr
  have hp : 0 < H := by exact_mod_cast g.width hr
  obtain ⟨hb,hd⟩ := g.base_width hr he₂
  refine ⟨he,⟨g.base,hw,by omega,?_,?_⟩,hr,hh,hp,hb,by unfold radius; omega,
    by unfold radius; omega,by unfold radius; omega,hd⟩
  · have hq : ⌊(X:ℝ)^((1:ℝ)/16)⌋₊ ≤ H := Nat.floor_le_of_le
      ((rpow_le_rpow_of_exponent_le g.base.le (by norm_num : (1:ℝ)/16 ≤ 0.665)).trans hr.lower)
    omega
  · exact (rpow_le_rpow_of_exponent_le g.base.le
      (by norm_num : (1:ℝ)/4 ≤ 0.33)).trans
      (hb.trans (Nat.cast_le.mpr (by unfold radius; omega)))

lemma SmoothingRange.toIoc (h : SmoothingRange X H A B e) :
    outer X H = Ioc (X-3*H-1) (X+3*H) := by
  have hw := h.room
  have hp := h.length
  ext n
  simp only [outer,mem_Icc,mem_Ioc]
  omega

lemma SmoothingRange.shift (h : SmoothingRange X H A B e) {i : ℕ} (hi : i ∈ range (A+1)) :
    LocalRange X H (X-2*H-i-1) (X+2*H-i) (e/2) ∧
    shifted X H i = Ioc (X-2*H-i-1) (X+2*H-i) := by
  rw [shifted_eq h.scale hi]
  have hw := h.room
  have hp := h.length
  have ha := h.scale.width
  rw [mem_range] at hi
  refine ⟨⟨h.span.lower,h.span.upper,by omega,by omega,by omega⟩,?_⟩
  ext n
  simp only [mem_Icc,mem_Ioc]
  omega

end Transfer
end Erdos470.Elementary
end
end

/- ## SmoothMass -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

open Erdos470.Smoothing PrimeReduction.Lattice

variable {A B U : ℕ}

lemma SmoothingRange.include (h : SmoothingRange X H A B e) (g : Grid X s) :
    outer X H ⊆ sample X := by
  rw [h.toIoc]
  exact g.include h.span (half_pos h.eps).le

lemma SmoothingRange.rescale_sum (h : SmoothingRange X H A B e) (g : Grid X s)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ sample X with P n, rescale H (smooth X H A B) n) =
      ((∑ n ∈ outer X H with P n, smooth X H A B n : ℝ):ℂ) / H := by
  rw [← sum_subset (filter_subset_filter P (h.include g))]
  · simp only [rescale,Complex.ofReal_sum,Finset.sum_div]
  · intro n hn hm
    have hz : smooth X H A B n = 0 := by
      by_contra hk
      exact hm (mem_filter.mpr ⟨h.window.support n hk,(mem_filter.mp hn).2⟩)
    simp [rescale,hz]

lemma SmoothingRange.total (h : SmoothingRange X H A B e) (g : Grid X s) :
    Transfer.total X (rescale H (smooth X H A B)) =
      ((∑ n ∈ outer X H, smooth X H A B n : ℝ):ℂ) / H := by
  simpa only [Transfer.total,Finset.filter_true] using h.rescale_sum g (fun _ => True)

lemma SmoothingRange.loss (h : SmoothingRange X H A B e) (g : Grid X s) (q : ℕ) :
    Transfer.loss X (rescale H (smooth X H A B)) q =
      |(∑ n ∈ outer X H with q ∣ n, smooth X H A B n) -
       (∑ n ∈ outer X H, smooth X H A B n)/q| / H := by
  rw [Transfer.loss,progression,h.rescale_sum g,h.total g,div_right_comm _ (H:ℂ),
    ← sub_div,norm_div,Complex.norm_natCast,← Complex.ofReal_natCast q,← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

lemma SmoothingRange.energy (h : SmoothingRange X H A B e) (g : Grid X s) :
    ‖against X (rescale H (smooth X H A B)) - Transfer.total X (rescale H (smooth X H A B))‖ =
      (∑ y ∈ centers X H, (fluct X H A (triangle B) y)^2) / (H:ℝ) := by
  rw [against,h.rescale_sum g,h.total g,← mul_div_assoc,← sub_div,norm_div,Complex.norm_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  unfold smooth
  rw [← variance h.kernel h.scale,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

lemma SmoothingRange.total_bound (h : SmoothingRange X H A B e) (g : Grid X s) (hU : 1 ≤ U)
    (hw : RationalWaves X (3*H) U (smooth X H A B)) :
    ‖Transfer.total X (rescale H (smooth X H A B))‖ ≤ 3/(U:ℝ) := by
  have hb := hw 1 le_rfl hU 0 (by simp) 0 (by rw [abs_zero]; positivity)
  simp only [quadWave,Int.cast_zero,zero_div,zero_mul,add_zero,phase_zero,mul_one,
    Nat.cast_mul,Nat.cast_ofNat] at hb
  rw [h.total g,norm_div,Complex.norm_natCast,Complex.ofReal_sum,div_le_iff₀ (g.width h.span)]
  exact hb.trans_eq (by ring)

lemma SmoothingRange.envelope (h : SmoothingRange X H A B e) (g : Grid X s) :
    Envelope X 2000 (rescale H (smooth X H A B))
      (constantOn (X-3*H-1) (X+3*H) (192/H)) := by
  have hp := g.width h.span
  have hh : (X:ℝ)^(0.65:ℝ) ≤ H :=
    (rpow_le_rpow_of_exponent_le g.base.le (by norm_num : (0.65:ℝ)≤0.665)).trans h.span.lower
  apply env_constant (by norm_num) h.span.order (g.include h.span (half_pos h.eps).le)
    (by positivity)
  · intro n
    by_cases hn : n ∈ Ioc (X-3*H-1) (X+3*H)
    · rw [constantOn,if_pos hn,rescale,norm_div,Complex.norm_natCast,Complex.norm_real,
        Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (h.window.size n) hp.le
    · have hz : smooth X H A B n = 0 := by
        by_contra hk
        exact hn (h.toIoc ▸ (show n ∈ outer X H from h.window.support n hk))
      simp [constantOn,rescale,hn,hz]
  · intro n hn
    obtain ⟨h₁,h₂⟩ := g.start h.span (half_pos h.eps).le hn
    exact_mod_cast (by omega : X ≤ 2000*n ∧ n ≤ 2000*X)
  · have hx := g.base
    gcongr
    norm_num
  · rw [h.span.card,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [h.span.length,hp]

lemma SmoothingRange.spread (h : SmoothingRange X H A B e) (g : Grid X s)
    (ht : (∑ q ∈ Icc 1 ⌊(X:ℝ)^(0.38:ℝ)⌋₊, (q.divisors.card:ℝ) *
      |(∑ n ∈ outer X H with q ∣ n, smooth X H A B n) -
       (∑ n ∈ outer X H, smooth X H A B n)/q|) ≤ η*H/log (X:ℝ)) :
    Transfer.spread X ⌊(X:ℝ)^(0.38:ℝ)⌋₊ (rescale H (smooth X H A B)) ≤ η/log (X:ℝ) := by
  simp only [Transfer.spread,h.loss g,← mul_div_assoc,← Finset.sum_div]
  rw [div_le_iff₀ (g.width h.span)]
  exact ht.trans_eq (by ring)

end Transfer
end Erdos470.Elementary
end
end

/- ## SmoothWaves -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

open Erdos470.Smoothing PrimeReduction.Lattice

variable {A B U : ℕ}

variable {a₀ : ℤ}

lemma rational_short (h : ShortWindow X H u v e) (p : ℤ) (q : ℕ) (β : ℝ) :
    let α := (p:ℝ)/(2*q*X)
    let f := short X H u v ((p:ℝ)/q) β
    pairing (Ioc u v) (primeError X) (quadratic X α β) / (H:ℂ) =
      against X f - total X f := by
  dsimp only
  rw [short_discrepancy h,pairing,Finset.sum_div]
  apply sum_congr rfl
  intro n _
  have hp : (primeError X n:ℂ) / H = primeDiff X H n := by
    unfold primeError primeDiff
    split <;> simp
  rw [← hp,div_mul_eq_mul_div]
  unfold quadratic shortPhase
  congr 4
  ring

lemma rational_shift (h : SmoothingRange X H A B e)
    {i j : ℕ} (hj : j ∈ range (A+1))
    (α β : ℝ) :
    let z : ℝ := 3*H+i-j
    ‖pairing (shifted X H i) (primeError X) (fun n => quadratic (X-3*H) α β (n+i-j))‖ =
      ‖pairing (shifted X H i) (primeError X) (quadratic X α (β+2*α*z))‖ := by
  let z : ℝ := 3*H+i-j
  have hr := h.room
  have ha := h.scale.width
  rw [mem_range] at hj
  have hc : pairing (shifted X H i) (primeError X) (fun n => quadratic (X-3*H) α β (n+i-j)) =
      phase (α*z^2+β*z) * pairing (shifted X H i) (primeError X)
        (quadratic X α (β+2*α*z)) := by
    unfold pairing
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    simp only [shifted,mem_filter,centers,mem_Icc] at hn
    have hu : j ≤ n+i := by omega
    have hph : quadratic (X-3*H) α β (n+i-j) =
        phase (α*z^2+β*z) * quadratic X α (β+2*α*z) n := by
      unfold quadratic
      rw [← phase_add,Nat.cast_sub hu,Nat.cast_add,Nat.cast_sub h.scale.large,Nat.cast_mul,
        Nat.cast_ofNat]
      congr 1
      unfold z
      ring
    dsimp only
    rw [hph]
    ring
  rw [hc,norm_mul,norm_phase,one_mul]

lemma rational_beta (h : SmoothingRange X H A B e)
    {i j : ℕ} (hi : i ∈ range (A+1)) (hj : j ∈ range (A+1))
    (hq : 1 ≤ q) (hp : a₀.natAbs ≤ U) (hb : |β| ≤ (U:ℝ)*(↑(3*H):ℝ)/X) :
    |β+2*((a₀:ℝ)/(2*q*X))*(3*H+i-j)| ≤ 10*(U:ℝ)*H/X := by
  have hX := h.scale.pos
  have ha := h.scale.width
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp' : |(a₀:ℝ)| ≤ U := by
    have ht := Int.ofNat_le.mpr hp
    rw [Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have hi' : (i:ℝ) ≤ H := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi)).trans ha
  have hj' : (j:ℝ) ≤ H := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hj)).trans ha
  have hz : |3*(H:ℝ)+i-j| ≤ 4*H := by
    have hi0 : 0 ≤ (i:ℝ) := by positivity
    have hj0 : 0 ≤ (j:ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ht : |2*((a₀:ℝ)/(2*q*X))| ≤ (U:ℝ)/X := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : (0:ℝ)<2*(q:ℝ)*X)]
    calc
      _ ≤ 2*((U:ℝ)/(2*1*X)) := by gcongr
      _ = _ := by ring
  push_cast at hb
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hb (mul_le_mul ht hz (abs_nonneg _) (by positivity))).trans (by
    rw [div_mul_eq_mul_div,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [show 0 ≤ (U:ℝ)*H by positivity])

lemma one_short_pair (ht : TestPrimes) (he : 0 < e) (he' : e ≤ 0.001)
    (hU : 1 ≤ U) (p : ℤ) (hq : 1 ≤ q) :
    ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v (e/2) →
      |β| ≤ 10*U*H/X →
      ‖pairing (Ioc u v) (primeError X) (quadratic X ((p:ℝ)/(2*q*X)) β)‖ ≤ (H:ℝ)/U := by
  have hU' : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  have he₂ : e/2 ≤ 0.001 := by linarith
  have h₁ := ht (half_pos he) he₂ (by linarith : 1 ≤ 10*(U:ℝ))
    (show (0:ℝ)<1/U by positivity) p q hq
  filter_upwards [h₁,eventually_shortWindow (half_pos he) he₂,ev_grid] with X ht hw g
  intro H u v β h hb
  have hm := ht H u v β h hb
  dsimp only at hm
  rw [← rational_short (hw H u v h) p q β,norm_div,Complex.norm_natCast,
    div_le_iff₀ (g.width h)] at hm
  exact hm.trans_eq (by ring)

theorem smooth_waves (ht : TestPrimes) (he : 0 < e) (he' : e ≤ 0.001)
    (hU : 1 ≤ U) :
    ∀ᶠ X : ℕ in atTop, ∀ H A B, SmoothingRange X H A B e →
      RationalWaves X (3*H) U (smooth X H A B) := by
  have ht' : ∀ᶠ X : ℕ in atTop, ∀ q ∈ Icc 1 U, ∀ p ∈ Icc (-(U:ℤ)) U,
      ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v (e/2) →
      |β| ≤ 10*U*H/X →
      ‖pairing (Ioc u v) (primeError X) (quadratic X ((p:ℝ)/(2*q*X)) β)‖ ≤ (H:ℝ)/U :=
    (eventually_all_finset _).mpr (fun q hq => (eventually_all_finset _).mpr
      (fun p _ => one_short_pair ht he he' hU p (mem_Icc.mp hq).1))
  filter_upwards [ht'] with X hw
  intro H A B h q hq hqu p hp β hb
  change ‖pairing (outer X H) (test X H A (triangle B))
    (quadratic (X-3*H) ((p:ℝ)/(2*q*X)) β)‖ ≤ _
  apply test_pair_bound h.kernel h.scale
  intro i hi j hj
  rw [rational_shift h hj]
  obtain ⟨h₁,h₂⟩ := h.shift hi
  rw [h₂]
  have hp' : p ∈ Icc (-(U:ℤ)) U := mem_Icc.mpr (by omega)
  refine (hw q (mem_Icc.mpr ⟨hq,hqu⟩) p hp' H _ _ _ h₁ (rational_beta h hi hj hq hp hb)).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)

end Transfer
end Erdos470.Elementary
end
end

/- ## ProgressionBessel -/
section
/-
# Finite Bessel inequality by absolute Gram row sums

The frequency map is arbitrary. No separation is assumed in this part.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic Erdos470.Smoothing

variable {s t : Finset ℕ} {x : ℕ → ℝ} {D : ℝ}

def waveGram (t : Finset ℕ) (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ‖∑ n ∈ t, phase ((x i-x j)*n)‖

theorem waveGram_nonneg (t : Finset ℕ) (x : ℕ → ℝ) (i j : ℕ) :
    0 ≤ waveGram t x i j := norm_nonneg _

theorem waveGram_symm (t : Finset ℕ) (x : ℕ → ℝ) (i j : ℕ) :
    waveGram t x i j = waveGram t x j i := by
  simp only [waveGram,← neg_sub (x j) (x i),neg_mul,phase_neg,← map_sum,Complex.norm_conj]

private lemma wave_schur (hg : ∀ i ∈ s, ∑ j ∈ s, waveGram t x i j ≤ D)
    (c : ℕ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * waveGram t x i j ≤
    (∑ i ∈ s, ‖c i‖^2) * D := by
  have h₁ : ∑ i ∈ s, ∑ j ∈ s, ‖c i‖^2 * waveGram t x i j ≤ (∑ i ∈ s, ‖c i‖^2) * D := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hg i hi) (sq_nonneg _)
  have h₂ : ∑ i ∈ s, ∑ j ∈ s, ‖c j‖^2 * waveGram t x i j ≤ (∑ i ∈ s, ‖c i‖^2) * D := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h₁
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [waveGram_symm t x i j]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [two_mul ((∑ i ∈ s, ‖c i‖^2)*D)]
  apply le_trans _ (add_le_add h₁ h₂)
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (‖c i‖-‖c j‖)])
    (waveGram_nonneg _ _ _ _)

private def synth (s : Finset ℕ) (x : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ s, c i * phase (x i*n)

private lemma synth_sq (hg : ∀ i ∈ s, ∑ j ∈ s, waveGram t x i j ≤ D)
    (c : ℕ → ℂ) :
    (∑ n ∈ t, ‖synth s x c n‖^2) ≤ (∑ i ∈ s, ‖c i‖^2)*D := by
  have he : ((∑ n ∈ t, ‖synth s x c n‖^2:ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * ∑ n ∈ t, phase ((x i-x j)*n) := by
    rw [Complex.ofReal_sum]
    simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,synth,map_sum,
      sum_mul_sum,map_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [sub_mul,phase_sub]
    ring
  have hm := norm_sum_le (s := s) (fun i => ∑ j ∈ s, c i * conj (c j) *
    ∑ n ∈ t, phase ((x i-x j)*n))
  rw [← he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at hm
  apply hm.trans
  apply le_trans _ (wave_schur hg c)
  refine sum_le_sum fun i _ => ?_
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_conj,waveGram,le_refl]

theorem wave_bessel (hD : 0 ≤ D) (hg : ∀ i ∈ s, ∑ j ∈ s, waveGram t x i j ≤ D)
    (f : ℕ → ℝ) :
    (∑ i ∈ s, ‖wave t f (x i)‖^2) ≤ (∑ n ∈ t, (f n)^2) * D := by
  let c (i : ℕ) := conj (wave t f (x i))
  let B := ∑ i ∈ s, ‖wave t f (x i)‖^2
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  rcases hB.eq_or_lt with hB0|hB0
  · change B ≤ _
    rw [← hB0]
    exact mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hD
  have hpair : (B:ℂ) = ∑ n ∈ t, (f n:ℂ) * synth s x c n := by
    simp only [B,Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,synth,mul_sum]
    rw [sum_comm (s := t)]
    refine sum_congr rfl fun i _ => ?_
    change wave t f (x i) * c i = _
    conv_lhs => rw [wave,sum_mul]
    exact sum_congr rfl fun n _ => by ring
  have habs : B ≤ ∑ n ∈ t, |f n| * ‖synth s x c n‖ := by
    have h := norm_sum_le t (fun n => (f n:ℂ) * synth s x c n)
    rw [← hpair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB] at h
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using h
  have hc : (∑ n ∈ t, ‖synth s x c n‖^2) ≤ B*D := by
    simpa only [c,Complex.norm_conj,B] using synth_sq hg c
  apply le_of_mul_le_mul_right _ hB0
  change B * B ≤ _
  rw [← sq, mul_right_comm, mul_assoc]
  apply (pow_le_pow_left₀ hB habs 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  simp only [sq_abs]
  exact mul_le_mul_of_nonneg_left hc (sum_nonneg fun _ _ => sq_nonneg _)

end Erdos470.Elementary
end
end

/- ## ProgressionDivisors -/
section
/-
# An elementary square mean for the divisor function

Expand the two divisor counts and sum first over multiples of their
least common multiple. The gcd identity reduces the answer to three
harmonic sums.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice

variable {Q X r d e : ℕ}

private lemma harmonic_multiples (hQ : Q ≤ 2*X+2) (hr : 1 ≤ r) :
    ∑ d ∈ Icc 1 Q with r ∣ d, (d:ℝ)⁻¹ ≤ (r:ℝ)⁻¹ * logScale X := by
  let s := (Icc 1 Q).filter (r ∣ ·)
  have inj : Set.InjOn (fun d => d/r) s := by
    intro i hi j hj he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (r * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
  have him (d : ℕ) (hd : d ∈ s) : d/r ∈ Icc 1 Q := by
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    obtain ⟨hp,hq⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd') hr,(Nat.div_le_self _ _).trans hq⟩
  have he (d : ℕ) (hd : d ∈ s) : (d:ℝ)⁻¹ = (r:ℝ)⁻¹ * (↑(d/r):ℝ)⁻¹ := by
    rw [← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' (mem_filter.mp hd).2]
  rw [sum_congr (s₁ := s) rfl he,← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_injective_nat (f := fun i => (i:ℝ)⁻¹)
    (fun d => d/r) him inj (fun _ _ => by positivity)).trans (sum_reciprocals hQ)) (by positivity)

private lemma gcd_totients (hd : d ∈ Icc 1 Q) (e : ℕ) :
    ((d.gcd e):ℝ) =
      ∑ r ∈ Icc 1 Q, if r ∣ d ∧ r ∣ e then (r.totient:ℝ) else 0 := by
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  have hg : 0 < d.gcd e := Nat.gcd_pos_of_pos_left _ hd₁
  have hgQ : d.gcd e ≤ Q := (Nat.gcd_le_left _ hd₁).trans hd₂
  have hs : (Icc 1 Q).filter (· ∣ d.gcd e) = (d.gcd e).divisors := by
    ext i
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,hg.ne'⟩
    · rintro ⟨hi,hn⟩
      exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hi,hn⟩),
        (Nat.le_of_dvd hg hi).trans hgQ⟩,hi⟩
  simp only [← Nat.dvd_gcd_iff]
  rw [← sum_filter,hs,← Nat.cast_sum,Nat.sum_totient]

private lemma inverse_lcm (hd : d ∈ Icc 1 Q) (he : e ∈ Icc 1 Q) :
    (↑(d.lcm e):ℝ)⁻¹ =
      ∑ r ∈ Icc 1 Q, if r ∣ d ∧ r ∣ e then
        (r.totient:ℝ) * ((d:ℝ)⁻¹ * (e:ℝ)⁻¹) else 0 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
  have he' : 0 < (e:ℝ) := by exact_mod_cast (mem_Icc.mp he).1
  have hl : 0 < (↑(d.lcm e):ℝ) :=
    by exact_mod_cast Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
  have hde : (↑(d.gcd e):ℝ)*↑(d.lcm e) = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  rw [show (↑(d.lcm e):ℝ)⁻¹ =
    (↑(d.gcd e):ℝ) * ((d:ℝ)⁻¹*(e:ℝ)⁻¹) by field_simp; linarith only [hde]]
  rw [gcd_totients hd e, sum_mul]
  simp only [ite_mul,zero_mul]

private lemma sum_inverse_lcm (hQ : Q ≤ 2*X+2) :
    ∑ d ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, (↑(d.lcm e):ℝ)⁻¹ ≤ (logScale X)^3 := by
  have hlog := logScale_pos X
  calc
    _ = ∑ d ∈ Icc 1 Q, ∑ r ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q,
        if r ∣ d ∧ r ∣ e then (r.totient:ℝ) * ((d:ℝ)⁻¹*(e:ℝ)⁻¹) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ he => inverse_lcm hd he
    _ = ∑ r ∈ Icc 1 Q, (r.totient:ℝ) * (∑ d ∈ Icc 1 Q with r ∣ d, (d:ℝ)⁻¹)^2 := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sq,sum_filter,sum_mul_sum]
      simp only [mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      by_cases hd : r ∣ d <;> by_cases he : r ∣ e <;> simp [hd,he]
    _ ≤ ∑ r ∈ Icc 1 Q, (r:ℝ)⁻¹ * (logScale X)^2 := by
      refine sum_le_sum fun r hr => ?_
      have hp : 0 < (r:ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
      have h₁ : (r.totient:ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
      have h₂ := harmonic_multiples hQ (mem_Icc.mp hr).1
      exact (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ 2) (sq_nonneg _)
        hp.le).trans_eq (by field_simp)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (sum_reciprocals hQ) (sq_nonneg _)).trans_eq (by ring)

private lemma divisor_count {q : ℕ} (hq : q ∈ Icc 1 Q) :
    (q.divisors.card:ℝ) = ∑ d ∈ Icc 1 Q, if d ∣ q then (1:ℝ) else 0 := by
  obtain ⟨hp,hu⟩ := mem_Icc.mp hq
  have hs : (Icc 1 Q).filter (· ∣ q) = q.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,Nat.ne_of_gt hp⟩
    · rintro ⟨hd,hn⟩
      exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,hn⟩),
        (Nat.le_of_dvd hp hd).trans hu⟩,hd⟩
  rw [sum_boole,hs]

theorem divisor_square_sum (hQ : Q ≤ 2*X+2) :
    ∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^2 ≤ Q * (logScale X)^3 := by
  have he : ∀ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^2 =
      ∑ d ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, if d.lcm e ∣ q then (1:ℝ) else 0 := by
    intro q hq
    rw [divisor_count hq,sq,sum_mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ q <;> by_cases he : e ∣ q <;> simp [Nat.lcm_dvd_iff,hd,he]
  rw [sum_congr rfl he,sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_inverse_lcm hQ) (Nat.cast_nonneg Q))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [sum_boole,show Icc 1 Q = Ioc 0 Q by ext; simp only [mem_Icc,mem_Ioc]; omega,
    Nat.Ioc_filter_dvd_card_eq_div,← div_eq_mul_inv]
  exact Nat.cast_div_le

end Erdos470.Elementary
end
end

/- ## ProgressionSpacing -/
section
/-
# Fourier samples with a fixed positive numerator

The fractions j/q are distinct as q ranges over [2j,Q]. The kernel
between two different samples has norm at most Q² divided by the
denominator difference. This avoids reducing any fraction.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic PrimeReduction.Lattice Erdos470.Smoothing

variable {Q X H A j q r : ℕ}

def sampleDenoms (Q j : ℕ) := (Icc 1 Q).filter (fun q => 2*j ≤ q)

def samplePoint (j q : ℕ) := (j:ℝ)/q

theorem sample_bound (hq : q ∈ sampleDenoms Q j) :
    0 ≤ samplePoint j q ∧ samplePoint j q ≤ 1/2 := by
  obtain ⟨hq,hj⟩ := mem_filter.mp hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
  unfold samplePoint
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hp]
  linarith only [show 2*(j:ℝ) ≤ q by exact_mod_cast hj]

private lemma interval_wave {t : ℝ} (ht : |t| ≤ 1/2) (a b : ℕ) :
    ‖∑ n ∈ Icc a b, phase (t*n)‖ * |t| ≤ 1 := by
  have he : (∑ n ∈ Icc a b, phase (t*n)) =
      phase (t*a)*Erdos470.Smoothing.box (b+1-a) t := by
    rw [show Icc a b = Ico a (b+1) by ext; simp only [mem_Icc,mem_Ico]; omega,
      sum_Ico_eq_sum_range,Erdos470.Smoothing.box,mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.cast_add,mul_add,phase_add]
  rw [he,norm_mul,norm_phase,one_mul]
  exact box_bound _ ht

private lemma sample_offdiag (hj : 1 ≤ j)
    (hq : q ∈ sampleDenoms Q j) (hr : r ∈ sampleDenoms Q j)
    (hqr : q < r) (X H : ℕ) :
    waveGram (centers X H) (samplePoint j) q r ≤ (Q:ℝ)^2 * (↑(r-q):ℝ)⁻¹ := by
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp (mem_filter.mp hr).1
  obtain ⟨ha,hb⟩ := sample_bound hq
  obtain ⟨hc,hd⟩ := sample_bound hr
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq₁
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr₁
  have hQ' := hq'.trans_le (Nat.cast_le.mpr hq₂)
  have hp : 0 < (↑(r-q):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hqr
  have he : (↑(r-q):ℝ)/(Q:ℝ)^2 ≤ |samplePoint j q - samplePoint j r| := by
    apply le_trans _ (le_abs_self _)
    calc
      _ ≤ (j:ℝ)*(↑(r-q):ℝ)/(q*(r:ℝ)) := by
        have hden : (q:ℝ)*r ≤ (Q:ℝ)^2 := by rw [sq]; gcongr
        exact div_le_div₀ (by positivity) (le_mul_of_one_le_left hp.le (by exact_mod_cast hj))
          (by positivity) hden
      _ = _ := by
        rw [Nat.cast_sub hqr.le]
        unfold samplePoint
        field_simp
  have hg : waveGram (centers X H) (samplePoint j) q r *
      |samplePoint j q - samplePoint j r| ≤ 1 :=
    interval_wave (by rw [abs_le]; constructor <;> linarith only [ha,hb,hc,hd]) _ _
  apply le_of_mul_le_mul_right _ (show 0 < (↑(r-q):ℝ)/(Q:ℝ)^2 by positivity)
  exact ((mul_le_mul_of_nonneg_left he (waveGram_nonneg _ _ _ _)).trans hg).trans_eq
    (by field_simp)

private lemma sample_row (hj : 1 ≤ j) (hQ : Q ≤ 2*X+2) (hs : Scale X H A)
    (hq : q ∈ sampleDenoms Q j) :
    ∑ r ∈ sampleDenoms Q j, waveGram (centers X H) (samplePoint j) q r ≤
      (4*(H:ℝ)+1) + 2*(Q:ℝ)^2*logScale X := by
  let s := sampleDenoms Q j
  let G (r : ℕ) := waveGram (centers X H) (samplePoint j) q r
  have hdiag : G q ≤ 4*(H:ℝ)+1 := by
    have hc : (centers X H).card = 4*H+1 := by rw [centers,Nat.card_Icc]; have := hs.large; omega
    unfold G waveGram
    exact (norm_sum_le _ _).trans_eq (by simp [hc])
  have hleft : ∑ r ∈ s with r < q, G r ≤ (Q:ℝ)^2*logScale X := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_reciprocals hQ) (sq_nonneg _))
    rw [mul_sum]
    apply le_trans _ (sum_injective_nat (s := s.filter fun r => r < q)
      (f := fun i => (Q:ℝ)^2*(i:ℝ)⁻¹) (fun r => q-r) ?_ ?_ (fun _ _ => by positivity))
    · refine sum_le_sum fun r hr => ?_
      obtain ⟨hr,hlt⟩ := mem_filter.mp hr
      unfold G
      rw [waveGram_symm]
      exact sample_offdiag hj hr hq hlt X H
    · intro r hr
      have := (mem_filter.mp hr).2
      have := (mem_Icc.mp (mem_filter.mp hq).1).2
      rw [mem_Icc]
      omega
    · intro i hi k hk hik
      simp only [mem_coe,mem_filter] at hi hk
      dsimp at hik
      omega
  have hright : ∑ r ∈ s with ¬r < q, G r ≤ 4*(H:ℝ)+1 + (Q:ℝ)^2*logScale X := by
    rw [← sum_filter_add_sum_filter_not _ (fun r => r = q)]
    apply add_le_add
    · rw [sum_filter,sum_ite_eq',if_pos (mem_filter.mpr ⟨hq,by omega⟩)]
      exact hdiag
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_reciprocals hQ) (sq_nonneg _))
    rw [mul_sum]
    apply le_trans _ (sum_injective_nat (s := (s.filter fun r => ¬r < q).filter fun r => ¬r = q)
      (f := fun i => (Q:ℝ)^2*(i:ℝ)⁻¹) (fun r => r-q) ?_ ?_ (fun _ _ => by positivity))
    · refine sum_le_sum fun r hr => ?_
      obtain ⟨hr,hne⟩ := mem_filter.mp hr
      obtain ⟨hr,hge⟩ := mem_filter.mp hr
      exact sample_offdiag hj hq hr (by omega) X H
    · intro r hr
      obtain ⟨hr,hne⟩ := mem_filter.mp hr
      obtain ⟨hr,hge⟩ := mem_filter.mp hr
      have := (mem_Icc.mp (mem_filter.mp hr).1).2
      rw [mem_Icc]
      omega
    · intro i hi k hk hik
      simp only [mem_coe,mem_filter] at hi hk
      dsimp at hik
      omega
  change ∑ r ∈ s, G r ≤ _
  rw [← sum_filter_add_sum_filter_not s (fun r => r < q)]
  exact (add_le_add hleft hright).trans_eq (by ring)

theorem sample_energy (hj : 1 ≤ j) (hQ : Q ≤ 2*X+2) (hs : Scale X H A)
    {k : ℕ → ℝ} (hk : Kernel A k) :
    ∑ q ∈ sampleDenoms Q j, ‖wave (centers X H) (fluct X H A k) (samplePoint j q)‖^2 ≤
      ((4*(H:ℝ)+1)*192^2) * ((4*(H:ℝ)+1) + 2*(Q:ℝ)^2*logScale X) := by
  have hlog := logScale_pos X
  apply (wave_bessel (by positivity) (fun _ hq => sample_row hj hQ hs hq) _).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc : (centers X H).card = 4*H+1 := by rw [centers,Nat.card_Icc]; have := hs.large; omega
  apply (sum_le_card_nsmul _ _ (192^2) ?_).trans_eq
  · rw [nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  intro y hy
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (fluct_bound hk hs hy) 2

end Erdos470.Elementary
end
end

/- ## ProgressionFinite -/
section
/-
# Finite divisor-weighted progression discrepancy

Pair the reflected frequencies, apply the triangular kernel bound and
sum by positive numerator. Bessel and the divisor second moment then
bound each numerator separately.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic PrimeReduction.Lattice Erdos470.Smoothing

variable {Q X H A B j q : ℕ}

def progressionError (s : Finset ℕ) (g : ℕ → ℝ) (q : ℕ) :=
  |(∑ n ∈ s with q ∣ n, g n) - (∑ n ∈ s, g n)/q|

def divisorDiscrepancy (s : Finset ℕ) (g : ℕ → ℝ) (Q : ℕ) :=
  ∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ) * progressionError s g q

private lemma positive_waves (s : Finset ℕ) (g : ℕ → ℝ) (hq : 1 ≤ q) :
    q * progressionError s g q ≤ ∑ j ∈ Ico 1 q, ‖wave s g (samplePoint j q)‖ := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have he : ∑ j ∈ Ico 1 q, wave s g (samplePoint j q) =
      ((q * (∑ n ∈ s with q ∣ n, g n) - ∑ n ∈ s, g n : ℝ):ℂ) := by
    have h := progression_fourier s g hq
    rw [← sum_range_add_sum_Ico _ hq,sum_range_one,Nat.cast_zero,zero_div] at h
    have hz : wave s g 0 = ((∑ n ∈ s, g n:ℝ):ℂ) := by simp [wave,phase]
    rw [hz] at h
    rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,← h,add_sub_cancel_left]
    rfl
  have h := norm_sum_le (Ico 1 q) (fun j => wave s g (samplePoint j q))
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  rw [progressionError, ← abs_of_pos hp, ← abs_mul, mul_sub, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
  exact h

private lemma paired_waves (s : Finset ℕ) (g : ℕ → ℝ) (hq : q ∈ Icc 1 Q) :
    q * progressionError s g q ≤
      2 * ∑ j ∈ Icc 1 Q with 2*j ≤ q, ‖wave s g (samplePoint j q)‖ := by
  obtain ⟨hp,hq⟩ := mem_Icc.mp hq
  apply (positive_waves s g hp).trans
  rw [← sum_filter_add_sum_filter_not (Ico 1 q) (fun j => 2*j ≤ q),two_mul]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro j hj
    simp only [mem_filter,mem_Ico,mem_Icc] at hj ⊢
    omega
  · let T := (Ico 1 q).filter (fun j => ¬2*j ≤ q)
    have he (j : ℕ) (hj : j ∈ T) :
        ‖wave s g (samplePoint j q)‖ = ‖wave s g (samplePoint (q-j) q)‖ := by
      have hjq := (mem_Ico.mp (mem_filter.mp hj).1).2
      have hpos : 0 < (q:ℝ) := by exact_mod_cast hp
      rw [samplePoint,samplePoint,Nat.cast_sub hjq.le,sub_div,div_self hpos.ne',
        wave_reflect,Complex.norm_conj]
    rw [sum_congr (s₁ := T) rfl he]
    apply sum_injective_nat (f := fun i => ‖wave s g (samplePoint i q)‖)
      (fun j => q-j) _ _ (fun _ _ => norm_nonneg _)
    · intro j hj
      simp only [T,mem_filter,mem_Ico,mem_Icc] at hj ⊢
      omega
    · intro i hi k hk hik
      simp only [T,mem_coe,mem_filter,mem_Ico] at hi hk
      dsimp at hik
      omega

private lemma sample_smoothed (hs : Scale X H A) (hb : 0 < B) (ha : 2*B ≤ A+2)
    (hj : 1 ≤ j) (hq : q ∈ sampleDenoms Q j) :
    (B:ℝ)^2 * ‖wave (outer X H) (test X H A (triangle B)) (samplePoint j q)‖ ≤
      q * ((j:ℝ)⁻¹ * (q * ‖wave (centers X H) (fluct X H A (triangle B))
        (samplePoint j q)‖)) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).1
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₀ := zero_lt_one.trans_le hj'
  have ht : |-samplePoint j q| ≤ 1/2 := by
    rw [abs_neg,abs_of_nonneg (sample_bound hq).1]
    exact (sample_bound hq).2
  let Y := ‖wave (range (A+1)) (triangle B) (-samplePoint j q)‖
  have hy : (B:ℝ)^2 * Y ≤ (q:ℝ)^2/j := by
    have hh := triangle_decay ha hb ht
    rw [neg_sq] at hh
    change Y * (j/(q:ℝ))^2 ≤ 1/(B:ℝ)^2 at hh
    have ht' : (B:ℝ)^2 * Y ≤ (q:ℝ)^2/(j:ℝ)^2 := by
      field_simp at hh ⊢
      exact hh
    exact ht'.trans (div_le_div_of_nonneg_left (by positivity) hj₀
      (le_self_pow₀ hj' (by norm_num)))
  rw [test_wave hs,norm_mul,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (by ring)

private lemma one_modulus (hs : Scale X H A) (hb : 0 < B) (ha : 2*B ≤ A+2)
    (hq : q ∈ Icc 1 Q) :
    (B:ℝ)^2 * progressionError (outer X H) (test X H A (triangle B)) q ≤
      2 * ∑ j ∈ Icc 1 Q with 2*j ≤ q, (j:ℝ)⁻¹ *
        (q * ‖wave (centers X H) (fluct X H A (triangle B)) (samplePoint j q)‖) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
  apply le_of_mul_le_mul_left _ hq'
  rw [mul_left_comm (q:ℝ) ((B:ℝ)^2)]
  apply (mul_le_mul_of_nonneg_left (paired_waves _ _ hq) (sq_nonneg _)).trans
  rw [mul_left_comm (q:ℝ) 2, mul_left_comm ((B:ℝ)^2) 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  exact sample_smoothed hs hb ha (mem_Icc.mp (mem_filter.mp hj).1).1
    (mem_filter.mpr ⟨hq,(mem_filter.mp hj).2⟩ : q ∈ sampleDenoms Q j)

def sampleBudget (X H Q : ℕ) :=
  ((Q:ℝ)^3*(logScale X)^3) *
  (((4*(H:ℝ)+1)*192^2) * ((4*(H:ℝ)+1) + 2*(Q:ℝ)^2*logScale X))

theorem sampleBudget_nonneg (X H Q : ℕ) : 0 ≤ sampleBudget X H Q := by
  have := logScale_pos X
  unfold sampleBudget
  positivity

private lemma sample_column (hs : Scale X H A) (hQ : Q ≤ 2*X+2) {k : ℕ → ℝ}
    (hk : Kernel A k) (hj : 1 ≤ j) :
    ∑ q ∈ sampleDenoms Q j, (q.divisors.card:ℝ) * q *
      ‖wave (centers X H) (fluct X H A k) (samplePoint j q)‖ ≤
        Real.sqrt (sampleBudget X H Q) := by
  have ht : ∑ q ∈ sampleDenoms Q j, ((q.divisors.card:ℝ) * q)^2 ≤
      (Q:ℝ)^3*(logScale X)^3 := by
    calc
      _ ≤ ∑ q ∈ sampleDenoms Q j, (q.divisors.card:ℝ)^2 * Q^2 := by
        refine sum_le_sum fun q hq => ?_
        have := (mem_Icc.mp (mem_filter.mp hq).1).2
        rw [mul_pow]
        gcongr
      _ ≤ ∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^2 * Q^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right (divisor_square_sum hQ) (sq_nonneg _)).trans_eq
          (by ring)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (sampleBudget_nonneg _ _ _),sampleBudget]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have := logScale_pos X
  exact mul_le_mul ht (sample_energy hj hQ hs hk) (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)

theorem progression_finite (hs : Scale X H A) (hb : 0 < B)
    (ha : 2*B ≤ A+2) (ha' : A+1 ≤ 3*B) (hQ : Q ≤ 2*X+2) :
    ((B:ℝ)^2 * divisorDiscrepancy (outer X H) (test X H A (triangle B)) Q)^2 ≤
      (2*logScale X)^2 * sampleBudget X H Q := by
  let F (j q : ℕ) := ‖wave (centers X H) (fluct X H A (triangle B)) (samplePoint j q)‖
  have hk := triangle_kernel hb ha ha'
  have hz : 0 ≤ divisorDiscrepancy (outer X H) (test X H A (triangle B)) Q :=
    sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  rw [← Real.sq_sqrt (sampleBudget_nonneg X H Q),← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold divisorDiscrepancy
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ) *
        (2 * ∑ j ∈ Icc 1 Q with 2*j ≤ q, (j:ℝ)⁻¹ * (q * F j q)) := by
      refine sum_le_sum fun q hq => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (one_modulus hs hb ha hq) (by positivity)
    _ = 2 * ∑ j ∈ Icc 1 Q, (j:ℝ)⁻¹ *
        ∑ q ∈ sampleDenoms Q j, (q.divisors.card:ℝ) * q * F j q := by
      simp only [sampleDenoms,sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
      split <;> ring
    _ ≤ 2 * ∑ j ∈ Icc 1 Q, (j:ℝ)⁻¹ * Real.sqrt (sampleBudget X H Q) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun j hj => ?_
      exact mul_le_mul_of_nonneg_left (sample_column hs hQ hk (mem_Icc.mp hj).1)
        (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_reciprocals hQ)
        (by norm_num)) (Real.sqrt_nonneg _)

end Erdos470.Elementary
end
end

/- ## ProgressionEstimate -/
section
/-
# Progressions for the triangular smoothing test

The square of the discrepancy multiplied by B⁴ costs
10⁷ X^1.9 H logScale(X)^6. The assumed lower bounds for B and H
leave a power of X to absorb all logarithms.
-/

open Filter Finset Real
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice Erdos470.Smoothing

variable {Q X H A B : ℕ} {ε : ℝ}

private lemma logs_small (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    10^7 * (logScale X)^8 ≤ ε^2 * (X:ℝ)^(0.08:ℝ) := by
  let δ := min 1 (ε^2/(10^7*5^8))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<0.01)).bound hδ),
    ht.eventually (eventually_ge_atTop 3)] with X h hx
  change (3:ℝ) ≤ X at hx
  have hx' : 1 < (X:ℝ) := by linarith
  have hl : 1 ≤ log (X:ℝ) :=
    (by linarith only [log_three_gt_d9] : (1:ℝ) ≤ log 3).trans (log_le_log (by norm_num) hx)
  have hl' : logScale X ≤ 5 * log (X:ℝ) := by
    have he := log_le_log (by positivity : 0 < 2*(X:ℝ)+2)
      (by linarith : 2*(X:ℝ)+2 ≤ 4*X)
    rw [log_mul (by norm_num) (by positivity)] at he
    unfold logScale
    linarith only [hl,he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  change ‖log (X:ℝ)‖ ≤ δ*‖(X:ℝ)^(0.01:ℝ)‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (log_pos hx'),abs_of_pos (by positivity)] at h
  have hpow : δ^8 ≤ δ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hδ.le hδ1 (by decide : 1 ≤ 8)
  have hδ' : 10^7 * (5*δ)^8 ≤ ε^2 := by
    rw [mul_pow,← mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hpow.trans (min_le_right _ _))
  have hlog := logScale_pos X
  calc
    _ ≤ 10^7 * (5 * (δ*(X:ℝ)^(0.01:ℝ)))^8 := by
      have := hl'.trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤5))
      gcongr
    _ = 10^7 * (5*δ)^8 * (X:ℝ)^(0.08:ℝ) := by
      rw [← mul_assoc (5:ℝ),mul_pow (5*δ),← rpow_mul_natCast (by positivity),
        show (0.01:ℝ)*(↑(8:ℕ):ℝ) = 0.08 by norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ' (by positivity)

private lemma sample_simplify (hx : 1 < (X:ℝ)) (hq : (Q:ℝ) ≤ (X:ℝ)^(0.38:ℝ))
    (hh : (X:ℝ)^(0.665:ℝ) ≤ H) (hH : (H:ℝ) ≤ (X:ℝ)^(2/3:ℝ)) :
    (2*logScale X)^2 * sampleBudget X H Q ≤
      10^7 * (X:ℝ)^(1.9:ℝ) * H * (logScale X)^6 := by
  have hl := logScale_ge X
  have hl' := logScale_pos X
  have hp := (one_le_rpow hx.le (by norm_num : (0:ℝ)≤0.665)).trans hh
  have hh' : (H:ℝ) ≤ ((X:ℝ)^(0.38:ℝ))^2 := by
    rw [← rpow_mul_natCast (by positivity)]
    exact hH.trans (rpow_le_rpow_of_exponent_le hx.le (by norm_num))
  have hs : 4*(H:ℝ)+1 + 2*(Q:ℝ)^2*logScale X ≤
      7*((X:ℝ)^(0.38:ℝ))^2*logScale X := by
    have ha := hh'.trans (le_mul_of_one_le_right (sq_nonneg _) hl)
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2) hl'.le
    linarith only [hp,ha,hb]
  have hz : 4*(H:ℝ)+1 ≤ 5*H := by linarith only [hp]
  have he : ((X:ℝ)^(0.38:ℝ))^5 = (X:ℝ)^(1.9:ℝ) := by
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  unfold sampleBudget
  calc
    _ ≤ (2*logScale X)^2 * ((((X:ℝ)^(0.38:ℝ))^3*(logScale X)^3) *
        ((5*H*192^2) * (7*((X:ℝ)^(0.38:ℝ))^2*logScale X))) := by gcongr
    _ = (4*5*192^2*7) * (X:ℝ)^(1.9:ℝ) * H * (logScale X)^6 := by rw [← he]; ring
    _ ≤ _ := by gcongr; norm_num

private lemma sample_target (hε : 0 < ε) (hx : 1 < (X:ℝ))
    (hl : 10^7 * (logScale X)^8 ≤ ε^2 * (X:ℝ)^(0.08:ℝ))
    (hh : (X:ℝ)^(0.665:ℝ) ≤ H) (hb : (X:ℝ)^(0.33:ℝ) ≤ B) :
    10^7 * (X:ℝ)^(1.9:ℝ) * H * (logScale X)^6 ≤
      ((B:ℝ)^2 * (ε*H/log (X:ℝ)))^2 := by
  have hlog := log_pos hx
  have hls : log (X:ℝ) ≤ logScale X := by
    unfold logScale
    exact (log_le_log (by positivity) (by linarith : (X:ℝ) ≤ 2*X+2)).trans
      (le_add_of_nonneg_left (by norm_num))
  have hpow : (X:ℝ)^(1.9:ℝ) * (X:ℝ)^(0.08:ℝ) ≤ (B:ℝ)^4 * H := by
    apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) hb 4) hh
      (by positivity) (by positivity))
    rw [← rpow_mul_natCast (by positivity),← rpow_add (by positivity),← rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0 < log (X:ℝ)^2 by positivity)
  calc
    _ ≤ 10^7 * (X:ℝ)^(1.9:ℝ) * H * (logScale X)^6 * (logScale X)^2 := by gcongr
    _ = (X:ℝ)^(1.9:ℝ) * H * (10^7 * (logScale X)^8) := by ring
    _ ≤ (X:ℝ)^(1.9:ℝ) * H * (ε^2 * (X:ℝ)^(0.08:ℝ)) := by gcongr
    _ = ((X:ℝ)^(1.9:ℝ) * (X:ℝ)^(0.08:ℝ)) * (ε^2 * H) := by ring
    _ ≤ (B:ℝ)^4 * H * (ε^2 * H) := by gcongr
    _ = _ := by field_simp

theorem progression_estimate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H A B : ℕ,
      Scale X H A → (X:ℝ)^(0.665:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(2/3:ℝ) →
      (X:ℝ)^(0.33:ℝ) ≤ B → 0 < B → 2*B ≤ A+2 → A+1 ≤ 3*B →
      let g := test X H A (triangle B)
      ∑ q ∈ Icc 1 ⌊(X:ℝ)^(0.38:ℝ)⌋₊, (q.divisors.card:ℝ) *
        |(∑ n ∈ outer X H with q ∣ n, g n) - (∑ n ∈ outer X H, g n)/q| ≤
          ε*H/log (X:ℝ) := by
  filter_upwards [logs_small hε] with X hl
  intro H A B hs hh hH hB hb ha ha'
  let Q := ⌊(X:ℝ)^(0.38:ℝ)⌋₊
  have hx := hs.pos
  have hq : (Q:ℝ) ≤ (X:ℝ)^(0.38:ℝ) := Nat.floor_le (by positivity)
  have hQ : Q ≤ 2*X+2 := by
    have he := hq.trans (rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.38:ℝ) ≤ 1))
    rw [rpow_one,Nat.cast_le] at he
    omega
  have hlog := log_pos hx
  have he := (progression_finite hs hb ha ha' hQ).trans ((sample_simplify hx hq hh hH).trans
    (sample_target hε hx hl hh hB))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (B:ℝ)^2)
  exact le_of_sq_le_sq he (by positivity)

end Erdos470.Elementary
end
end

/- ## SmoothTest -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

open Erdos470.Smoothing PrimeReduction.Lattice

variable {A B U : ℕ}

/-- Uniform estimates for the progression sums and the mean of the test. -/
theorem smooth_inputs (ht : TestPrimes) (he : 0 < e) (he' : e ≤ 0.001) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ H A B, SmoothingRange X H A B e →
      let F := rescale H (smooth X H A B)
      ‖total X F‖ ≤ η ∧ spread X ⌊(X:ℝ)^(0.38:ℝ)⌋₊ F ≤ η/log (X:ℝ) := by
  obtain ⟨U,hu⟩ := exists_nat_gt (max 1 (3/η))
  have hU : 1 ≤ U := by exact_mod_cast (le_max_left _ _).trans hu.le
  have hu' : 3/(U:ℝ) ≤ η := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hη).mp ((le_max_right _ _).trans hu.le)
  filter_upwards [smooth_waves ht he he' hU,progression_estimate hη,ev_grid] with X hw hp g
  intro H A B h
  have hh := h.span.upper.trans (rpow_le_rpow_of_exponent_le g.base.le
    (show (2:ℝ)/3-e/2 ≤ 2/3 by linarith))
  exact ⟨(h.total_bound g hU (hw H A B h)).trans hu',
    h.spread g (hp H A B h.scale h.span.lower hh h.start h.pos h.two h.three)⟩

/-- The average squared error is arbitrarily small for an appropriate
fixed band of exponents below 2/3. -/
theorem smooth_variance (hbil : SmallBilinear) (ht : TestPrimes) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 0.001 ∧
      ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, onScale X H e →
        (∑ y ∈ centers X H,
          (fluct X H (width X H) (triangle (radius X H)) y)^2) ≤ ε * H := by
  let τ := ε/3
  have hp : 0 < τ := by unfold τ; positivity
  obtain ⟨δ,K,η,hδ,hδ',hK,hk,hη,ha⟩ := transfer (by norm_num : (1:ℝ)≤2000) hp
  have hh := ha 0.36 (by norm_num) (by norm_num)
  rw [show (0.36:ℝ)+0.02=0.38 by norm_num,show (1:ℝ)-0.36=0.64 by norm_num] at hh
  let E := τ/(K:ℝ)
  obtain ⟨e,U,he,he',hU,hb⟩ := hbil hδ hδ' hK (by unfold E; positivity : 0 < E)
  refine ⟨e,he,he',?_⟩
  filter_upwards [ev_grid,hh,hb,smooth_inputs ht he he' (lt_min hη hp),smooth_waves ht he he' hU]
    with X g hh hb hi hw
  intro H hs
  have h := smoothing_range g hs he he'
  let A := width X H
  let B := radius X H
  let F := rescale H (smooth X H A B)
  obtain ⟨hm,hl⟩ := hi H A B h
  have ha := hh F _ (h.envelope g) (hm.trans (min_le_left _ _))
    (hl.trans (div_le_div_of_nonneg_right (min_le_left _ _) (log_pos g.base).le))
  have hz := combined_bound g.base (hb H (smooth X H A B) _ hs h.window h.rate (hw H A B h))
  have hf : ‖against X F‖ ≤ τ+τ := by
    have hu : K*E = τ := mul_div_cancel₀ _ (by positivity : (K:ℝ) ≠ 0)
    exact (norm_le_norm_sub_add _ _).trans (add_le_add ha (hz.trans_eq hu))
  apply (div_le_iff₀ (g.width h.span)).mp
  rw [← h.energy g]
  exact (norm_sub_le _ _).trans ((add_le_add hf (hm.trans (min_le_right _ _))).trans_eq
    (by unfold τ; ring))

theorem local_variance (hbil : SmallBilinear) (ht : TestPrimes) : LocalVariance := by
  obtain ⟨e,he,he',hv⟩ := smooth_variance hbil ht (by norm_num : (0:ℝ)<1/100000)
  refine ⟨e,he,he',?_⟩
  filter_upwards [hv] with X hv
  intro H h
  linarith only [hv H h]

end Transfer
end Erdos470.Elementary
end
end

/- ## LocalScales -/
section
/-
# Admissible scales for local prime pairs

Every H in the power range in LocalVariance satisfies the numerical
window conditions for large X. Dividing the largest scale successively
by four gives a family of disjoint first-prime ranges of cardinality
at least e log(X)/16.
-/

open Filter Real Finset
open Erdos470.Smoothing
noncomputable section
namespace Erdos470.Elementary.Transfer
namespace Abundance

variable {X H A B y w i j p q : ℕ} {e C : ℝ} {k : ℕ → ℝ}

structure Sizes (X H A : ℕ) : Prop where
  x : 1 < (X:ℝ)
  h_pos : 0 < H
  short : 10000*H ≤ X
  long : X ≤ H*H
  cubic : 2700*(H*H*H) ≤ X*X
  a1 : 1000*H*A ≤ X
  a2 : X < 1000*H*(A+1)

lemma ev_sizes (he : 0 < e) (he' : e ≤ 0.001) :
    ∀ᶠ X : ℕ in atTop, ∀ H, onScale X H e → Sizes X H (width X H) := by
  filter_upwards [ev_pow_one,ev_smaller (by linarith : 2/3-e/2 < 1) 10000,
    ev_smaller (by linarith : (2/3-e/2)*3 < 2) 2700] with X hx hs hc
  intro H hH
  have hh : 0 < H := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hH.1)
  refine ⟨hx,hh,?_,?_,?_,Nat.mul_div_le _ _,?_⟩
  · rw [rpow_one] at hs
    exact_mod_cast ((mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ) ≤ 10000)).trans hs)
  · have hl : (X:ℝ) ≤ (H:ℝ)*(H:ℝ) := by
      apply le_trans _ (mul_self_le_mul_self (by positivity) hH.1)
      rw [← rpow_add (by positivity)]
      exact (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hx.le (by linarith))
    exact_mod_cast hl
  · have ht : 2700*((H:ℝ)*H*H) ≤ (X:ℝ)*X := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_self_le_mul_self (by positivity) hH.2)
          hH.2 (by positivity) (by positivity)) (by norm_num)) ?_
      rw [← rpow_add (by positivity),← rpow_add (by positivity),← sq (X:ℝ)]
      rw [show 2/3-e/2+(2/3-e/2)+(2/3-e/2) = (2/3-e/2)*3 by ring]
      simpa using hc
    exact_mod_cast ht
  · rw [width,mul_add,mul_one,mul_comm (1000*H) (_ / _)]
    exact Nat.lt_div_mul_add (by positivity)

def levels (X : ℕ) (e : ℝ) := range (⌊e*log (X:ℝ)/16⌋₊ + 1)

def span (X : ℕ) (e : ℝ) (j : ℕ) := ⌊(X:ℝ)^(2/3-e/2)/(4:ℝ)^j⌋₊

lemma shrink_bound (hx : 1 < (X:ℝ)) (he : 0 < e) (hj : j ∈ levels X e) :
    (4:ℝ)^j ≤ (X:ℝ)^(e/4) := by
  have hw := log_pos hx
  rw [levels,mem_range,Nat.lt_succ_iff] at hj
  have ht : (j:ℝ) ≤ e*log (X:ℝ)/16 :=
    (Nat.le_floor_iff (by positivity)).mp hj
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow (by positivity)]
  have hf : log 4 ≤ 3 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [ht,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg j),Nat.cast_nonneg (α:=ℝ) j]

lemma ev_levels (he : 0 < e) (he' : e ≤ 0.001) :
    ∀ᶠ X : ℕ in atTop, ∀ j ∈ levels X e, onScale X (span X e j) e := by
  filter_upwards [ev_pow_one,ev_smaller (by linarith : 2/3-e < 2/3-3*e/4) 2]
    with X hx hl
  intro j hj
  have hf := Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^(2/3-e/2)/(4:ℝ)^j)
  refine ⟨?_,hf.trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))⟩
  have hm : 2*(X:ℝ)^(2/3-e) ≤ (X:ℝ)^(2/3-e/2)/(4:ℝ)^j := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul hl (shrink_bound hx he hj) (by positivity) (by positivity))
    rw [← rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith)
  unfold span
  linarith only [hm,Nat.lt_floor_add_one ((X:ℝ)^(2/3-e/2)/(4:ℝ)^j),
    one_le_rpow hx.le (by linarith : 0 ≤ 2/3-e)]

end Abundance

open Abundance

theorem local_primes (h : LocalVariance) : Erdos470.LocalPrimes := by
  obtain ⟨e,he,he',hv⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hv.and ((ev_sizes he he').and (ev_levels he he')))
  refine ⟨M,fun X hX => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hM X hX
  have hh := h₃ 0 (by simp [levels])
  have s := h₂ _ hh
  have hv' := h₁ _ hh
  obtain ⟨B,hB,hp⟩ := bad_bound
    ((mul_le_mul_of_nonneg_right (by norm_num : (5000:ℝ) ≤ 100000)
      (sum_nonneg fun _ _ => sq_nonneg _)).trans hv')
  exact ⟨_,_,B,s.h_pos,s.short,s.long,s.cubic,s.a1,s.a2,hB,hp⟩

end Erdos470.Elementary.Transfer
end
end

open Filter Finset Real Erdos470.Elementary.Transfer

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2.H3]
  intro ht hb
  have h₁ : TestPrimes := by
    intro e T ε he he' hT hε p q hq
    filter_upwards [ht e T ε he he' hT hε p q hq] with X hX
    intro H u v β h hβ
    exact hX H u v β h.lower h.upper h.left h.order h.right hβ
  have h₂ : SmallBilinear := by
    intro δ ε K hδ hd hk he
    obtain ⟨e,T,hp,hu,hT,hx⟩ := hb δ ε K hδ hd hk he
    refine ⟨e,T,hp,hu,hT,?_⟩
    filter_upwards [hx] with X hX
    intro H g L h w hL hw
    exact hX H g L h.1 h.2 w.sep w.diff_nonneg w.support w.size w.step hL hw
  exact local_primes (local_variance h₂ h₁)
