import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2_H1_R1

/-!
# Periodic rough cancellation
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

theorem norm_phase_sub_one_le (t : ℝ) : ‖phase t-1‖ ≤ 2*Real.pi*|t| := by
  rw [norm_phase_sub_one, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos Real.pi_pos])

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

@[simp] theorem norm_stdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 :=
  AddChar.norm_apply _ _

/-- Forward transform with a factor 1/N and a negative sign. -/
def hat (f : ZMod N → ℂ) (k : ZMod N) : ℂ := (N:ℂ)⁻¹ * ZMod.dft f k

theorem hat_apply (f : ZMod N → ℂ) (k : ZMod N) :
    hat f k = (N:ℂ)⁻¹ * ∑ t : ZMod N, ZMod.stdAddChar (-(t*k)) * f t := rfl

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

def band (X : ℕ) (a b : ℝ) := Ioc ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊

def harmonic (X z : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ band X a b, (rho z n : ℂ) * ξ n * phase (u * log (n:ℝ)) / n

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

/-- A first Mertens estimate via the factorization of n!. -/

lemma primes_le_filter (n : ℕ) :
    (Icc 1 n).filter Nat.Prime = n.primesLE := by
  ext p
  rw [mem_filter,mem_Icc,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩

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

private lemma power_error {p : ℕ} (hp : p.Prime) :
    log (p:ℝ)/((p:ℝ)-1) ≤ log (p:ℝ)/p + 4*(p:ℝ)^((-3:ℝ)/2) := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith only [ht]
  have hp1 : (0:ℝ) < (p:ℝ)-1 := by linarith only [ht]
  have hl := log_le_rpow_div hp0.le (by norm_num : (0:ℝ)<1/2)
  have he : (p:ℝ)^((1:ℝ)/2) = (p:ℝ)^((-3:ℝ)/2)*(p:ℝ)^2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hp0]
    norm_num
  apply sub_le_iff_le_add'.mp
  rw [show log (p:ℝ)/(p-1:ℝ) - log (p:ℝ)/p =
    log (p:ℝ)/((p:ℝ)*((p:ℝ)-1)) by field_simp; ring]
  rw [div_le_iff₀ (by positivity)]
  apply hl.trans
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left (show (p:ℝ) ≤ p*(p-1:ℝ) by nlinarith)
    (by positivity : 0 ≤ (p:ℝ)^((-3:ℝ)/2))]

def errorConst : ℝ := ∑' n : ℕ, (n:ℝ)^((-3:ℝ)/2)

theorem prime_reciprocal_upper (n : ℕ) :
    (∑ p ∈ n.primesLE, log (p:ℝ)/((p:ℝ)-1)) ≤
      (∑ p ∈ n.primesLE, log (p:ℝ)/p) + 4*errorConst := by
  have hsum : Summable (fun n : ℕ => (n:ℝ)^((-3:ℝ)/2)) := Real.summable_nat_rpow.mpr (by norm_num)
  have h : (∑ p ∈ n.primesLE, (p:ℝ)^((-3:ℝ)/2)) ≤ errorConst :=
    hsum.sum_le_tsum _ (fun _ _ => by positivity)
  refine (sum_le_sum (fun p hp => power_error (Nat.mem_primesLE.mp hp).2)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  gcongr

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

theorem reciprocal_lower {n : ℕ} (hn : 1 ≤ n) :
    log (n:ℝ) ≤ (∑ p ∈ n.primesLE, log (p:ℝ)/p) + (1+4*errorConst) := by
  have hn0 : (0:ℝ) < n := by positivity
  have h : log (n.factorial:ℝ) ≤ (n:ℝ)*(∑ p ∈ n.primesLE, log (p:ℝ)/((p:ℝ)-1)) := by
    rw [factorial_identity,mul_sum]
    apply sum_le_sum
    intro p hp
    have hq := (Nat.mem_primesLE.mp hp).2
    have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hq.one_lt.le)
    rw [mul_div_left_comm, mul_comm (log (p:ℝ))]
    exact mul_le_mul_of_nonneg_right (prime_factorial_bounds hq).2 hl
  apply le_of_mul_le_mul_left _ hn0
  linarith only [h,(log_factorial_bounds hn).1,mul_le_mul_of_nonneg_left
    (prime_reciprocal_upper n) hn0.le]

theorem mertens :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    |(∑ p ∈ Icc 1 n with p.Prime, log (p:ℝ)/p) - log (n:ℝ)| ≤ C := by
  have he : 0 ≤ errorConst := tsum_nonneg fun _ => by positivity
  refine ⟨3+4*errorConst,by linarith,fun n hn => ?_⟩
  rw [primes_le_filter, abs_le]
  constructor
  · linarith only [reciprocal_lower hn]
  · linarith only [reciprocal_upper hn,he]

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

/- ## Resonance -/
section
/-
# A finite alternative for a rectangular exponential sum

If the sum is large, many column phases are near integers. A close pair
gives a small denominator. Counting the same hits a second time improves
the approximation to the scale of the reciprocal area.
-/

open Finset
noncomputable section
namespace PrimeReduction.Cyclic

theorem phase_int (m : ℤ) : phase m = 1 := by
  rw [phase, Complex.ofReal_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- Count separated points in a closed interval by deleting its rightmost point. -/
theorem separated_count {ι : Type} [LinearOrder ι] {s : Finset ι} {L R d : ℝ}
    {f : ι → ℝ} (hd : 0 < d) (hLR : L ≤ R)
    (hf : ∀ i ∈ s, L ≤ f i ∧ f i ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + d ≤ f j) :
    (s.card:ℝ) ≤ 1 + (R-L)/d := by
  classical
  induction s using Finset.induction_on_max generalizing R with
  | empty => simp; exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hLR) hd.le)
  | insert a s hmax ih =>
    have ha := hf a (mem_insert_self _ _)
    have hne : a ∉ s := fun h => (hmax a h).false
    have hsmall (i : ι) (hi : i ∈ s) : L ≤ f i ∧ f i ≤ f a - d := by
      have hi' : i ∈ insert a s := mem_insert_of_mem hi
      exact ⟨(hf i hi').1,le_sub_iff_add_le.mpr
        (hsep i hi' a (mem_insert_self _ _) (hmax i hi))⟩
    rw [card_insert_of_notMem hne, Nat.cast_add, Nat.cast_one]
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := hs
      have h0 := (hsmall i hi).1.trans (hsmall i hi).2
      have h1 := ih h0 hsmall (fun j hj k hk =>
        hsep j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      apply (add_le_add_left h1 1).trans
      field_simp
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero, zero_add]
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hLR) hd.le)

variable {A B : ℕ} {T θ : ℝ} {s : Finset ℕ}

end PrimeReduction.Cyclic
end
end

/- ## HDeriv -/
section
/-
# Discrete derivative bounds for sums in turns

On a monotone arc, division by the chord makes an exponential sum telescope.
The increment is signed. Its reciprocal decreases on either side of zero.
-/
open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def inc (φ : ℕ → ℝ) (i : ℕ) : ℝ := φ (i + 1) - φ i
def derivativeResidue (φ : ℕ → ℝ) (m : ℤ) (i : ℕ) : ℝ := inc φ i - (m : ℝ)

private def chordInv (x : ℝ) : ℂ := (phase x - 1)⁻¹

private theorem chord_pos {x : ℝ} (hx : 0 < |x|) (hx' : |x| ≤ 1/2) :
    0 < ‖phase x - 1‖ := (by linarith : 0 < 4*|x|).trans_le (le_norm_phase_sub_one hx')

private theorem chord_norm {x : ℝ} (hx : 0 < |x|) (hx' : |x| ≤ 1/2) :
    ‖chordInv x‖ ≤ |x|⁻¹ := by
  rw [chordInv, norm_inv]
  exact (inv_le_inv₀ (chord_pos hx hx') hx).mpr (by linarith [le_norm_phase_sub_one hx'])

private theorem chord_motion {x y : ℝ} (hx : 0 < |x|) (hy : 0 < |y|)
    (hx' : |x| ≤ 1/2) (hy' : |y| ≤ 1/2) (hs : 0 < x * y) (hxy : x ≤ y) :
    ‖chordInv x - chordInv y‖ ≤ x⁻¹ - y⁻¹ := by
  have hx0 := chord_pos hx hx'
  have hy0 := chord_pos hy hy'
  rw [chordInv, chordInv, inv_sub_inv (norm_pos_iff.mp hx0) (norm_pos_iff.mp hy0),
    sub_sub_sub_cancel_right, norm_div, norm_mul, inv_sub_inv (abs_pos.mp hx) (abs_pos.mp hy)]
  have hnum : ‖phase y - phase x‖ ≤ 16 * (y-x) := by
    have h := norm_phase_sub_one_le (y-x)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    rw [show phase y - phase x = (phase (y-x) - 1) * phase x by
      rw [sub_mul, one_mul, ← phase_add, sub_add_cancel], norm_mul, norm_phase, mul_one]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (sub_nonneg.mpr hxy))
  have hden : 16 * (x * y) ≤ ‖phase x - 1‖ * ‖phase y - 1‖ := by
    rw [← abs_of_pos hs, abs_mul, show 16 * (|x| * |y|) = 4 * |x| * (4 * |y|) by ring]
    exact mul_le_mul (le_norm_phase_sub_one hx') (le_norm_phase_sub_one hy')
      (by positivity) hx0.le
  rw [div_le_div_iff₀ (by positivity) hs]
  calc
    _ ≤ (16 * (y-x)) * (x*y) := mul_le_mul_of_nonneg_right hnum hs.le
    _ = (y-x) * (16 * (x*y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hxy)

private theorem phase_telescope (φ : ℕ → ℝ) (m : ℤ) (i : ℕ)
    (h : 0 < |derivativeResidue φ m i|) (h' : |derivativeResidue φ m i| ≤ 1/2) :
    phase (φ i) = (phase (φ (i+1)) - phase (φ i)) * chordInv (derivativeResidue φ m i) := by
  have he : phase (φ (i+1)) = phase (φ i) * phase (derivativeResidue φ m i) := by
    rw [derivativeResidue, phase_sub, phase_int, map_one, mul_one, ← phase_add, inc, add_sub_cancel]
  rw [he, show phase (φ i) * phase (derivativeResidue φ m i) - phase (φ i) =
      phase (φ i) * (phase (derivativeResidue φ m i) - 1) by ring, chordInv, mul_assoc,
    mul_inv_cancel₀ (norm_pos_iff.mp (chord_pos h h')), mul_one]

/-- A bounded amplitude with successive differences controlled by L. -/
structure Amp (s : Finset ℕ) (w : ℕ → ℂ) (A L : ℝ) : Prop where
  norm_le : ∀ i ∈ s, ‖w i‖ ≤ A
  step : ∀ i ∈ s, i+1 ∈ s → ‖w (i+1) - w i‖ ≤ L

theorem Amp.restrict {s t : Finset ℕ} {w : ℕ → ℂ} {A L : ℝ}
    (hw : Amp s w A L) (h : t ⊆ s) : Amp t w A L :=
  ⟨fun i hi => hw.norm_le i (h hi), fun i hi hi' => hw.step i (h hi) (h hi')⟩

structure Arc (s : Finset ℕ) (d : ℕ → ℝ) (D : ℝ) : Prop where
  bounds : ∀ i ∈ s, D ≤ |d i| ∧ |d i| ≤ 1/2
  same : ∀ i ∈ s, ∀ j ∈ s, 0 < d i * d j
  mono : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → d i ≤ d j

theorem Arc.restrict {s t : Finset ℕ} {d : ℕ → ℝ} {D : ℝ}
    (hd : Arc s d D) (h : t ⊆ s) : Arc t d D :=
  ⟨fun i hi => hd.bounds i (h hi), fun i hi j hj => hd.same i (h hi) j (h hj),
    fun i hi j hj => hd.mono i (h hi) j (h hj)⟩

variable {a b : ℕ} {A L D : ℝ} {w : ℕ → ℂ} {φ : ℕ → ℝ} {m : ℤ}

private theorem arc_aux (hab : a ≤ b) (hD : 0 < D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a (b+1)) w A L) (hd : Arc (Ico a (b+1)) (derivativeResidue φ m) D) :
    ‖(∑ i ∈ Ico a (b+1), w i * phase (φ i)) -
      w b * phase (φ (b+1)) * chordInv (derivativeResidue φ m b)‖ ≤
      A * (2 * D⁻¹ - (derivativeResidue φ m b)⁻¹) +
      L * ∑ i ∈ Ico a (b+1), |derivativeResidue φ m i|⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha : a ∈ Ico a (a+1) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    obtain ⟨hl, hu⟩ := hd.bounds _ ha
    have h := hD.trans_le hl
    have hi := (inv_le_inv₀ h hD).mpr hl
    have hii : (derivativeResidue φ m a)⁻¹ ≤ D⁻¹ := (le_abs_self _).trans (by rwa [abs_inv])
    rw [Nat.Ico_succ_singleton, sum_singleton, sum_singleton]
    rw [show w a * phase (φ a) - w a * phase (φ (a+1)) * chordInv (derivativeResidue φ m a) =
        -(w a * phase (φ a) * chordInv (derivativeResidue φ m a)) by
      have ht := congrArg (w a * ·) (phase_telescope φ m a h hu)
      linear_combination ht,
      norm_neg, norm_mul, norm_mul, norm_phase, mul_one]
    exact (mul_le_mul (hw.norm_le _ ha) ((chord_norm h hu).trans hi)
      (norm_nonneg _) hA).trans (by nlinarith [show 0 ≤ L * |derivativeResidue φ m a|⁻¹ by positivity])
  | succ b hab ih =>
    have hsub : Ico a (b+1) ⊆ Ico a (b+1+1) :=
      fun i hi => mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
    specialize ih (hw.restrict hsub) (hd.restrict hsub)
    have hb : b ∈ Ico a (b+1+1) := mem_Ico.mpr ⟨hab, by omega⟩
    have hc : b+1 ∈ Ico a (b+1+1) := mem_Ico.mpr ⟨by omega, by omega⟩
    obtain ⟨hb₁, hb₂⟩ := hd.bounds _ hb
    obtain ⟨hc₁, hc₂⟩ := hd.bounds _ hc
    have hv := chord_motion (hD.trans_le hb₁) (hD.trans_le hc₁) hb₂ hc₂
      (hd.same _ hb _ hc) (hd.mono _ hb _ hc (by omega))
    have ht : w (b+1) * phase (φ (b+1)) =
        w (b+1) * ((phase (φ (b+1+1)) - phase (φ (b+1))) * chordInv (derivativeResidue φ m (b+1))) :=
      congrArg (w (b+1) * ·) (phase_telescope φ m (b+1) (hD.trans_le hc₁) hc₂)
    rw [sum_Ico_succ_top (show a ≤ b+1 by omega), sum_Ico_succ_top (show a ≤ b+1 by omega)]
    set S := ∑ i ∈ Ico a (b+1), w i * phase (φ i)
    rw [show S + w (b+1) * phase (φ (b+1)) -
          w (b+1) * phase (φ (b+1+1)) * chordInv (derivativeResidue φ m (b+1)) =
        (S - w b * phase (φ (b+1)) * chordInv (derivativeResidue φ m b)) +
        (w b * phase (φ (b+1)) * (chordInv (derivativeResidue φ m b) - chordInv (derivativeResidue φ m (b+1))) +
        (w b - w (b+1)) * phase (φ (b+1)) * chordInv (derivativeResidue φ m (b+1))) by
      linear_combination ht]
    refine (norm_add_le _ _).trans ((add_le_add ih (norm_add_le _ _)).trans ?_)
    rw [norm_mul, norm_mul, norm_phase, mul_one, norm_mul (a := (w b - w (b+1)) * _),
      norm_mul (w b - w (b+1)), norm_phase, mul_one, norm_sub_rev (w b)]
    have h₁ := mul_le_mul (hw.norm_le _ hb) hv (norm_nonneg _) hA
    have h₂ := mul_le_mul (hw.step _ hb hc) (chord_norm (hD.trans_le hc₁) hc₂)
      (norm_nonneg _) hL
    linarith

theorem arc_bound (hD : 0 < D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a b) w A L) (hd : Arc (Ico a b) (derivativeResidue φ m) D) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      4 * A / D + L * ∑ i ∈ Ico a b, |derivativeResidue φ m i|⁻¹ := by
  by_cases hab : a < b
  · cases b with
    | zero => omega
    | succ b =>
      have hb : b ∈ Ico a (b+1) := mem_Ico.mpr ⟨by omega, by omega⟩
      have h := arc_aux (Nat.le_of_lt_succ hab) hD hA hL hw hd
      obtain ⟨hl, hu⟩ := hd.bounds _ hb
      have hx := hD.trans_le hl
      have hi := (inv_le_inv₀ hx hD).mpr hl
      have hii : -(derivativeResidue φ m b)⁻¹ ≤ D⁻¹ := (neg_le_abs _).trans (by rwa [abs_inv])
      have ht : ‖w b * phase (φ (b+1)) * chordInv (derivativeResidue φ m b)‖ ≤ A * D⁻¹ := by
        rw [norm_mul, norm_mul, norm_phase, mul_one]
        exact mul_le_mul (hw.norm_le _ hb) ((chord_norm hx hu).trans hi) (norm_nonneg _) hA
      refine (norm_le_norm_sub_add _ _).trans ((add_le_add h ht).trans ?_)
      rw [div_eq_mul_inv]
      nlinarith
  · rw [Ico_eq_empty_of_le (le_of_not_gt hab), sum_empty, sum_empty, norm_zero]
    positivity

/-- A simpler first derivative estimate when the amplitude has small total variation. -/
theorem arc_coarse (hD : 0 < D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a b) w A L) (hd : Arc (Ico a b) (derivativeResidue φ m) D) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      (4 * A + L * ((Ico a b).card : ℝ)) / D := by
  have h : (∑ i ∈ Ico a b, |derivativeResidue φ m i|⁻¹) ≤ (Ico a b).card * D⁻¹ := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (Ico a b)
      (fun i => |derivativeResidue φ m i|⁻¹) D⁻¹ (fun i hi =>
        (inv_le_inv₀ (hD.trans_le (hd.bounds _ hi).1) hD).mpr (hd.bounds _ hi).1)
  exact (arc_bound hD hA hL hw hd).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h hL)).trans_eq (by ring))

/-- Harmonic sum on a separated set, in any order of increasing values. -/
theorem separated_reciprocals {ι : Type} [LinearOrder ι] (s : Finset ι)
    {f : ι → ℝ} {d D R : ℝ} (hd : 0 < d) (hD : 0 < D) (hR : D ≤ R)
    (hb : ∀ i ∈ s, D ≤ f i ∧ f i ≤ R)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + d ≤ f j) :
    (∑ i ∈ s, (f i)⁻¹) ≤ D⁻¹ + (log R - log D) / d := by
  classical
  induction s using Finset.induction_on_max generalizing R with
  | empty =>
    rw [sum_empty]
    exact add_nonneg (by positivity) (div_nonneg
      (sub_nonneg.mpr (log_le_log hD hR)) hd.le)
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => (ha a h).false
    rw [sum_insert hna]
    obtain ⟨hl,hu⟩ := hb a (mem_insert_self _ _)
    have hpos := hD.trans_le hl
    have hsub (i : ι) (hi : i ∈ s) : D ≤ f i ∧ f i ≤ f a - d :=
      ⟨(hb i (mem_insert_of_mem hi)).1, le_sub_iff_add_le.mpr
        (hs i (mem_insert_of_mem hi) a (mem_insert_self _ _) (ha i hi))⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · rw [sum_empty, add_zero]
      exact ((inv_le_inv₀ hpos hD).mpr hl).trans
        (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (log_le_log hD hR)) hd.le))
    have hR' := (hsub i hi).1.trans (hsub i hi).2
    specialize ih hR' hsub (fun j hj k hk => hs j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have hpos' := hD.trans_le hR'
    have hlog := log_le_sub_one_of_pos (div_pos hpos' hpos)
    rw [log_div hpos'.ne' hpos.ne', sub_div, div_self hpos.ne'] at hlog
    have hinv : (f a)⁻¹ ≤ (log R - log (f a - d)) / d := by
      rw [le_div_iff₀ hd, mul_comm, ← div_eq_mul_inv]
      linarith [log_le_log hpos hu]
    exact (add_le_add hinv ih).trans_eq (by ring)

def NInterval (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k : ℕ, i ≤ k → k ≤ j → k ∈ s

theorem NInterval.ico (a b : ℕ) : NInterval (Ico a b) := by
  exact fun i hi j hj _ hik hkj => mem_Ico.mpr
    ⟨(mem_Ico.mp hi).1.trans hik, hkj.trans_lt (mem_Ico.mp hj).2⟩

theorem NInterval.exists_ico {s : Finset ℕ} (hs : NInterval s) :
    ∃ a b, s = Ico a b := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact ⟨0,0,by simp⟩
  refine ⟨s.min' h,s.max' h+1,?_⟩
  ext k
  rw [mem_Ico, Nat.lt_succ_iff]
  exact ⟨fun hk => ⟨s.min'_le _ hk, s.le_max' _ hk⟩, fun ⟨h₁,h₂⟩ =>
    hs _ (s.min'_mem h) _ (s.max'_mem h) k h₁ h₂⟩

/-- Separated rising phase increments. Only the lower bound is required on individual
steps. The upper bound controls the total range of all increments. -/
structure Rise (s : Finset ℕ) (f : ℕ → ℝ) (d R : ℝ) : Prop where
  lower : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + d ≤ f j
  upper : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → f j ≤ f i + R

theorem Rise.mono {s : Finset ℕ} {f : ℕ → ℝ} {d R : ℝ}
    (hr : Rise s f d R) (hd : 0 < d) (i : ℕ) (hi : i ∈ s)
    (j : ℕ) (hj : j ∈ s) (h : i ≤ j) : f i ≤ f j := by
  rcases h.eq_or_lt with rfl | h'
  · exact le_rfl
  · exact (le_add_of_nonneg_right hd.le).trans (hr.lower _ hi _ hj h')

end Erdos470.Elementary
end
end

/- ## HSecond -/
section
/-
# Monotone second derivative estimates

Group the phase increments according to their nearest integer and cut the cell
into a short central interval and two arcs. The result includes both an estimate
for general Lipschitz amplitudes and a simpler small-variation estimate.
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {a b : ℕ} {A L D d R M : ℝ} {w : ℕ → ℂ} {φ : ℕ → ℝ} {m : ℤ}
variable {s : Finset ℕ}

private theorem round_mono_real (x y : ℝ) (h : x ≤ y) : round x ≤ round y := by
  rw [round_eq, round_eq]
  exact Int.floor_mono (by linarith)

theorem round_cells {f : ℕ → ℝ} (hd : 0 < d) (hR : 0 ≤ R)
    (hr : Rise (Ico a b) f d R) :
    (((Ico a b).image (fun i => round (f i))).card : ℝ) ≤ 2 + R := by
  by_cases hab : a < b
  · have ha : a ∈ Ico a b := mem_Ico.mpr ⟨le_rfl,hab⟩
    have hm : ∀ m ∈ (Ico a b).image (fun i => round (f i)),
        f a - 1/2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ f a + R + 1/2 := by
      intro m hm
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      have hh := abs_le.mp (abs_sub_round (f i))
      constructor
      · linarith [hr.mono hd _ ha _ hi (mem_Ico.mp hi).1]
      · linarith [hr.upper _ ha _ hi (mem_Ico.mp hi).1]
    refine (separated_count (f := fun z : ℤ => (z:ℝ)) (d := 1) zero_lt_one
      (by linarith : f a - 1/2 ≤ f a + R + 1/2) hm ?_).trans_eq (by ring)
    intro i _ j _ hij
    exact_mod_cast Int.add_one_le_of_lt hij
  · rw [Ico_eq_empty_of_le (le_of_not_gt hab), image_empty, card_empty, Nat.cast_zero]
    positivity

private theorem cell_interval (hd : 0 < d) (hr : Rise (Ico a b) (inc φ) d R) :
    NInterval ((Ico a b).filter (fun i => round (inc φ i) = m)) := by
  intro i hi j hj k hik hkj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have hk := NInterval.ico a b _ hi _ hj k hik hkj
  have h₁ := round_mono_real _ _ (hr.mono hd _ hi _ hk hik)
  have h₂ := round_mono_real _ _ (hr.mono hd _ hk _ hj hkj)
  exact mem_filter.mpr ⟨hk, by omega⟩

private theorem residue_le_half (h : round (inc φ a) = m) :
    |derivativeResidue φ m a| ≤ 1/2 := by
  rw [derivativeResidue, ← h]
  exact abs_sub_round _

private theorem cell_arcs (hD : 0 < D) (hd : 0 < d)
    (hr : Rise (Ico a b) (inc φ) d R)
    (hs : s = (Ico a b).filter (fun i => round (inc φ i) = m)) :
    let f := derivativeResidue φ m
    let lo := s.filter (fun i => f i ≤ -D)
    let hi := (s.filter (fun i => ¬ f i ≤ -D)).filter (fun i => D ≤ f i)
    NInterval lo ∧ Arc lo f D ∧ NInterval hi ∧ Arc hi f D := by
  dsimp only
  subst s
  have hc := cell_interval (m := m) hd hr
  have incM (i : ℕ) (hi : i ∈ (Ico a b).filter (fun i => round (inc φ i) = m))
      (j : ℕ) (hj : j ∈ (Ico a b).filter (fun i => round (inc φ i) = m)) (ij : i ≤ j) :
      derivativeResidue φ m i ≤ derivativeResidue φ m j :=
    sub_le_sub (hr.mono hd _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 ij) le_rfl
  refine ⟨?_,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
  · intro i hi j hj k ik kj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hk := hc _ (mem_filter.mp hi).1 _ hj k ik kj
    exact mem_filter.mpr ⟨hk, (incM _ hk _ hj kj).trans hj'⟩
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact ⟨(by linarith [neg_le_abs (derivativeResidue φ m i)]),residue_le_half (mem_filter.mp hi).2⟩
  · intro i hi j hj
    exact mul_pos_of_neg_of_neg
      ((mem_filter.mp hi).2.trans_lt (neg_neg_of_pos hD))
      ((mem_filter.mp hj).2.trans_lt (neg_neg_of_pos hD))
  · exact fun _ hi _ hj => incM _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
  · intro i hi j hj k ik kj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    have hi₀ := (mem_filter.mp hi).1
    have hk := hc _ hi₀ _ (mem_filter.mp (mem_filter.mp hj).1).1 k ik kj
    have hk' := hi'.trans (incM _ hi₀ _ hk ik)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk,by linarith⟩,hk'⟩
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact ⟨hi'.trans (le_abs_self _),residue_le_half (mem_filter.mp (mem_filter.mp hi).1).2⟩
  · exact fun _ hi _ hj =>
      mul_pos (hD.trans_le (mem_filter.mp hi).2) (hD.trans_le (mem_filter.mp hj).2)
  · exact fun _ hi _ hj => incM _ (mem_filter.mp (mem_filter.mp hi).1).1
      _ (mem_filter.mp (mem_filter.mp hj).1).1

theorem amp_trivial (hw : Amp s w A L) (φ : ℕ → ℝ) :
    ‖∑ i ∈ s, w i * phase (φ i)‖ ≤ s.card * A := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s
    (fun i => ‖w i * phase (φ i)‖) A (fun i hi => by
      rw [norm_mul, norm_phase, mul_one]; exact hw.norm_le i hi)

private theorem cell_bound (hD : 0 < D) (hd : 0 < d) (hA : 0 ≤ A)
    (hw : Amp (Ico a b) w A L) (hr : Rise (Ico a b) (inc φ) d R)
    (harc : ∀ t ⊆ Ico a b, NInterval t → Arc t (derivativeResidue φ m) D →
      ‖∑ i ∈ t, w i * phase (φ i)‖ ≤ M) :
    ‖∑ i ∈ Ico a b with round (inc φ i) = m, w i * phase (φ i)‖ ≤
      2 * M + (1 + 2 * D / d) * A := by
  let f := derivativeResidue φ m
  let t := (Ico a b).filter (fun i => round (inc φ i) = m)
  let lo := t.filter (fun i => f i ≤ -D)
  let u := t.filter (fun i => ¬ f i ≤ -D)
  let hi := u.filter (fun i => D ≤ f i)
  let mid := u.filter (fun i => ¬ D ≤ f i)
  have st : t ⊆ Ico a b := filter_subset _ _
  have su : u ⊆ Ico a b := (filter_subset _ _).trans st
  have sm : mid ⊆ Ico a b := (filter_subset _ _).trans su
  have hl : ∀ i ∈ mid, -D ≤ f i ∧ f i ≤ D := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact ⟨(lt_of_not_ge (mem_filter.mp hi).2).le,(lt_of_not_ge hi').le⟩
  have hn : (mid.card:ℝ) ≤ 1 + 2 * D / d := by
    rw [show 2 * D = D - -D by ring]
    refine separated_count hd (by linarith) hl (fun i hi j hj ij => ?_)
    dsimp only [f, derivativeResidue]
    linarith [hr.lower i (sm hi) j (sm hj) ij]
  have hmid := (amp_trivial (hw.restrict sm) φ).trans (mul_le_mul_of_nonneg_right hn hA)
  obtain ⟨hlo,alo,hhi,ahi⟩ := cell_arcs (m := m) (s := t) hD hd hr rfl
  have hlo' := harc lo ((filter_subset _ _).trans st) hlo alo
  have hhi' := harc hi ((filter_subset _ _).trans su) hhi ahi
  rw [← sum_filter_add_sum_filter_not t (fun i => f i ≤ -D),
    ← sum_filter_add_sum_filter_not u (fun i => D ≤ f i)]
  exact (norm_add_le _ _).trans
    ((add_le_add hlo' ((norm_add_le _ _).trans (add_le_add hhi' hmid))).trans_eq (by ring))

theorem second_raw (hD : 0 < D) (hd : 0 < d) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hw : Amp (Ico a b) w A L) (hr : Rise (Ico a b) (inc φ) d R)
    (harc : ∀ m : ℤ, ∀ t ⊆ Ico a b, NInterval t → Arc t (derivativeResidue φ m) D →
      ‖∑ i ∈ t, w i * phase (φ i)‖ ≤ M) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      (2 + R) * (2 * M + (1 + 2 * D / d) * A) := by
  let g := fun i => round (inc φ i)
  let t := (Ico a b).image g
  have hm : ∀ i ∈ Ico a b, g i ∈ t := fun i hi => mem_image_of_mem g hi
  rw [← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le _ _).trans ?_
  have hb := sum_le_card_nsmul t
    (fun m => ‖∑ i ∈ Ico a b with g i = m, w i * phase (φ i)‖)
    (2 * M + (1 + 2 * D / d) * A)
    (fun m _ => cell_bound hD hd hA hw hr (harc m))
  rw [nsmul_eq_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (round_cells hd hR hr) (by positivity))

theorem second_coarse {P : ℝ} (hd : 0 < d) (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a b) w A L) (hr : Rise (Ico a b) (inc φ) d R)
    (hP : ((Ico a b).card:ℝ) ≤ P) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      (2+R) * (2 * ((4*A + L*P) / √d) + (1 + 2 * √d / d) * A) := by
  have hP₀ := (Nat.cast_nonneg _).trans hP
  refine second_raw (sqrt_pos.mpr hd) hd hR hA (by positivity) hw hr ?_
  intro m t ht hc H
  obtain ⟨i,j,rfl⟩ := hc.exists_ico
  refine (arc_coarse (sqrt_pos.mpr hd) hA hL (hw.restrict ht) H).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr (card_le_card ht)).trans hP) hL)) (sqrt_nonneg d)

theorem second_simple {P : ℝ} (hD : 0 < D) (hD₁ : D ≤ 1)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a b) w A L) (hr : Rise (Ico a b) (inc φ) (D^2) R)
    (hP : ((Ico a b).card:ℝ) ≤ P) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      (2+R) * ((11*A + 2*L*P) / D) := by
  have h := second_coarse (sq_pos_of_pos hD) hR hA hL hw hr hP
  rw [sqrt_sq hD.le] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  field_simp
  nlinarith

end Erdos470.Elementary
end
end

/- ## ProdGram -/
section
/-
# A finite weighted Gram inequality

This is the Cauchy step shared by the two large-value bounds in §4.
Neither the functions nor their coefficients need be nonzero.
-/

open Finset Real
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {ι ν : Type}

private def alignPhase (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

private theorem alignPhase_mul (z : ℂ) : alignPhase z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h, alignPhase]
  have h₁ := norm_ne_zero_iff.mpr h
  have h₂ : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁
  rw [alignPhase, div_mul_eq_mul_div, mul_comm (conj z), Complex.mul_conj',
    div_eq_iff h₂, pow_two]

private theorem norm_alignPhase_le (z : ℂ) : ‖alignPhase z‖ ≤ 1 := by
  rw [alignPhase, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  by_cases h : z = 0
  · simp [h]
  · exact (div_self (norm_ne_zero_iff.mpr h)).le

private theorem weighted_cauchy_sq (J : Finset ν) (a w : ν → ℂ) (c b : ν → ℝ)
    (hc : ∀ n ∈ J, 0 ≤ c n) (hb : ∀ n ∈ J, 0 ≤ b n)
    (ha : ∀ n ∈ J, ‖a n‖ ^ 2 ≤ c n * b n) :
    ‖∑ n ∈ J, a n * w n‖ ^ 2 ≤ (∑ n ∈ J, c n) * ∑ n ∈ J, b n * ‖w n‖ ^ 2 := by
  have hle : ‖∑ n ∈ J, a n * w n‖ ≤ ∑ n ∈ J, √(c n) * (√(b n) * ‖w n‖) := by
    apply norm_sum_le_of_le
    intro n hn
    rw [norm_mul, ← mul_assoc, ← Real.sqrt_mul (hc _ hn)]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (ha n hn)) (norm_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
  apply (sum_mul_sq_le_sq_mul_sq J (fun n => √(c n)) (fun n => √(b n) * ‖w n‖)).trans_eq
  congr 1
  · exact sum_congr rfl fun i hi => Real.sq_sqrt (hc i hi)
  · exact sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hb i hi)]

/-- The quadratic form of the Gram matrix, with the auxiliary phases written out. -/
theorem weighted_gram_expand (S : Finset ι) (J : Finset ν) (F : ι → ν → ℂ)
    (w : ι → ℂ) (b : ν → ℝ) :
    ((∑ n ∈ J, b n * ‖∑ i ∈ S, w i * F i n‖^2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (w i * conj (w j)) *
        ∑ n ∈ J, (b n : ℂ) * (F i n * conj (F j n)) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
    map_sum, map_mul, sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro n _
  ring

private theorem weighted_gram_le (S : Finset ι) (J : Finset ν) (F : ι → ν → ℂ)
    (w : ι → ℂ) (b : ν → ℝ) (hw : ∀ i, ‖w i‖ ≤ 1) (hb : ∀ n ∈ J, 0 ≤ b n) :
    (∑ n ∈ J, b n * ‖∑ i ∈ S, w i * F i n‖^2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖∑ n ∈ J, (b n : ℂ) * (F i n * conj (F j n))‖ := by
  have h₀ : 0 ≤ ∑ n ∈ J, b n * ‖∑ i ∈ S, w i * F i n‖^2 :=
    sum_nonneg fun n hn => mul_nonneg (hb n hn) (sq_nonneg _)
  rw [← abs_of_nonneg h₀, ← Real.norm_eq_abs, ← Complex.norm_real, weighted_gram_expand]
  apply norm_sum_le_of_le
  intro i _
  apply norm_sum_le_of_le
  intro j _
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hw i) (norm_nonneg _) (hw j))

/-- A finite weighted large-value inequality via Cauchy and the Gram matrix. -/
theorem prod_gram_le (S : Finset ι) (J : Finset ν) (F : ι → ν → ℂ) (a : ν → ℂ)
    (c b : ν → ℝ) (R : ℝ) (hR : 0 ≤ R) (hc : ∀ n ∈ J, 0 ≤ c n)
    (hb : ∀ n ∈ J, 0 ≤ b n) (ha : ∀ n ∈ J, ‖a n‖^2 ≤ c n * b n)
    (h : ∀ i ∈ S, R ≤ ‖∑ n ∈ J, a n * F i n‖) :
    R^2 * (S.card:ℝ)^2 ≤ (∑ n ∈ J, c n) *
      ∑ i ∈ S, ∑ j ∈ S, ‖∑ n ∈ J, (b n:ℂ) * (F i n * conj (F j n))‖ := by
  let z i := ∑ n ∈ J, a n * F i n
  let w i := alignPhase (z i)
  let W n := ∑ i ∈ S, w i * F i n
  have hid : ∑ n ∈ J, a n * W n = ((∑ i ∈ S, ‖z i‖ : ℝ) : ℂ) := by
    simp_rw [W, Finset.mul_sum]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [← alignPhase_mul (z i)]
    change _ = w i * (∑ n ∈ J, a n * F i n)
    rw [Finset.mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have h₁ : R * S.card ≤ ‖∑ n ∈ J, a n * W n‖ := by
    rw [hid, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), mul_comm]
    simpa using (sum_le_sum h)
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h₁ _).trans
    ((weighted_cauchy_sq J a W c b hc hb ha).trans
      (mul_le_mul_of_nonneg_left
        (weighted_gram_le S J F w b (fun _ => norm_alignPhase_le _) hb)
        (sum_nonneg hc)))

end Erdos470.Elementary
end
end

/- ## HShift -/
section
/-
# Shift averaging

The translates of the input form the columns of a finite matrix.
Its Gram matrix records the correlations over all nonnegative shifts.
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {a b k l K : ℕ}

private def differenced (a b : ℕ) (z : ℕ → ℂ) (k i : ℕ) : ℂ :=
  if i ∈ Ico (a+k) (b+k) then z (i-k) else 0

private theorem shifted_sum (a b : ℕ) (z : ℕ → ℂ) (hk : k < K) :
    (∑ i ∈ Ico a (b+K), differenced a b z k i) = ∑ i ∈ Ico a b, z i := by
  have hsub : Ico (a+k) (b+k) ⊆ Ico a (b+K) :=
    fun _ hi => mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
  rw [← sum_subset (f := differenced a b z k) hsub (fun i _ hi => if_neg hi), ← sum_Ico_add']
  apply sum_congr rfl
  intro i hi
  have h : i+k ∈ Ico (a+k) (b+k) := mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
  simp [differenced,h]

private theorem shifted_corr (a b : ℕ) (z : ℕ → ℂ) (hkl : k ≤ l) (hl : l < K) :
    (∑ i ∈ Ico a (b+K), differenced a b z k i * conj (differenced a b z l i)) =
      ∑ i ∈ Ico a (b-(l-k)), z (i+(l-k)) * conj (z i) := by
  have hsub : Ico (a+l) (b-(l-k)+l) ⊆ Ico a (b+K) :=
    fun _ hi => mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
  have hzero (i : ℕ) (_ : i ∈ Ico a (b+K)) (hi : i ∉ Ico (a+l) (b-(l-k)+l)) :
      differenced a b z k i * conj (differenced a b z l i) = 0 := by
    by_cases h : i ∈ Ico (a+k) (b+k)
    · have h' : i ∉ Ico (a+l) (b+l) := by simp only [mem_Ico] at *; omega
      simp only [differenced, if_neg h', map_zero, mul_zero]
    · simp only [differenced, if_neg h, zero_mul]
  rw [← sum_subset hsub hzero, ← sum_Ico_add']
  apply sum_congr rfl
  intro i hi
  have hk : i+l ∈ Ico (a+k) (b+k) := mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
  have hl' : i+l ∈ Ico (a+l) (b+l) := mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
  simp only [differenced, if_pos hk, if_pos hl', Nat.add_sub_cancel,
    show i+l-k = i+(l-k) by omega]

private theorem row_le (A : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hs : ∀ i j, A i j = A j i)
    (hf : ∀ i j, i ≤ j → j < K → A i j = g (j-i))
    (hk : k ∈ range K) :
    (∑ l ∈ range K, A k l) ≤ 2 * ∑ h ∈ range K, g h := by
  have hk' := mem_range.mp hk
  rw [← sum_filter_add_sum_filter_not (range K) (fun l => k ≤ l), two_mul]
  apply add_le_add
  · let s := (range K).filter (fun l => k ≤ l)
    let f := fun l => l-k
    have hi : Set.InjOn f s := by
      intro i hi j hj hij
      simp only [s, mem_coe, mem_filter, mem_range, f] at hi hj hij
      omega
    have ht : s.image f ⊆ range K := by
      intro i h
      obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp (mem_filter.mp hl).1))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => hg i))
    rw [sum_image hi]
    exact le_of_eq (sum_congr rfl fun i hi =>
      hf _ _ (mem_filter.mp hi).2 (mem_range.mp (mem_filter.mp hi).1))
  · let s := (range K).filter (fun l => ¬ k ≤ l)
    let f := fun l => k-l
    have hi : Set.InjOn f s := by
      intro i hi j hj hij
      simp only [s, mem_coe, mem_filter, mem_range, f] at hi hj hij
      omega
    have ht : s.image f ⊆ range K := by
      intro i h
      obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) hk')
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => hg i))
    rw [sum_image hi]
    exact le_of_eq (sum_congr rfl fun i hi =>
      (hs k i).trans (hf _ _ (lt_of_not_ge (mem_filter.mp hi).2).le hk'))

/-- A finite differencing inequality valid even when fewer than K terms are present. -/
theorem shift_gram (a b : ℕ) (z : ℕ → ℂ) (hK : 1 ≤ K) :
    ‖∑ i ∈ Ico a b, z i‖^2 * K ≤ (((Ico a b).card:ℝ) + K) *
      (2 * ∑ h ∈ range K, ‖∑ i ∈ Ico a (b-h), z (i+h) * conj (z i)‖) := by
  let J := Ico a (b+K)
  let A := fun k l => ‖∑ i ∈ J, differenced a b z k i * conj (differenced a b z l i)‖
  let g := fun h => ‖∑ i ∈ Ico a (b-h), z (i+h) * conj (z i)‖
  have hs (k l : ℕ) : A k l = A l k := by
    unfold A
    rw [← Complex.norm_conj (∑ i ∈ J, differenced a b z k i * conj (differenced a b z l i)), map_sum]
    apply congrArg (fun x : ℂ => ‖x‖)
    apply sum_congr rfl
    intro i _
    rw [map_mul, starRingEnd_self_apply, mul_comm]
  have hf (i j : ℕ) (hij : i ≤ j) (hj : j < K) : A i j = g (j-i) := by
    unfold A J g
    rw [shifted_corr a b z hij hj]
  have h₀ := prod_gram_le (range K) J (differenced a b z) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) ‖∑ i ∈ Ico a b, z i‖ (norm_nonneg _) (by simp) (by simp) (by simp)
    (fun i hi => by simp only [one_mul, J, shifted_sum a b z (mem_range.mp hi), le_refl])
  simp only [card_range, Complex.ofReal_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h₀
  have hrow := sum_le_card_nsmul (range K) (fun k => ∑ l ∈ range K, A k l)
    (2 * ∑ h ∈ range K, g h) (fun k hk => row_le A g (fun _ => norm_nonneg _) hs hf hk)
  rw [card_range, nsmul_eq_mul] at hrow
  have hc : (J.card:ℝ) ≤ (Ico a b).card + (K:ℝ) := by
    unfold J
    rw [Nat.card_Ico, Nat.card_Ico]
    exact_mod_cast (by omega : b + K - a ≤ b - a + K)
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mul_assoc, ← sq]
  exact h₀.trans ((mul_le_mul hc hrow
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem shift_average (a b : ℕ) (z : ℕ → ℂ) (hK : 1 ≤ K)
    (hz : ∀ i ∈ Ico a b, ‖z i‖ ≤ 1) :
    ‖∑ i ∈ Ico a b, z i‖^2 * K ≤ (((Ico a b).card:ℝ) + K) *
      (2 * ((Ico a b).card + ∑ h ∈ Ico 1 K,
        ‖∑ i ∈ Ico a (b-h), z (i+h) * conj (z i)‖)) := by
  refine (shift_gram a b z hK).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity))
  rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive _ (Nat.zero_le 1) hK,
    Nat.Ico_succ_singleton, sum_singleton, Nat.sub_zero]
  simp only [Nat.add_zero]
  refine add_le_add ?_ le_rfl
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul, mul_one] using sum_le_card_nsmul (Ico a b)
    (fun i => ‖z i * conj (z i)‖) 1 (fun i hi => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (hz _ hi) (norm_nonneg _) (hz _ hi))

/-- Uniform correlation form for real phases. -/
theorem shift_phase (a b : ℕ) (φ : ℕ → ℝ) (hK : 1 ≤ K)
    {P E : ℝ} (hP : ((Ico a b).card:ℝ) ≤ P) (hK' : (K:ℝ) ≤ P) (hE : 0 ≤ E)
    (hc : ∀ h ∈ Ico 1 K, ‖∑ i ∈ Ico a (b-h), phase (φ (i+h) - φ i)‖ ≤ E) :
    ‖∑ i ∈ Ico a b, phase (φ i)‖^2 ≤ 4*P*(P/K + E) := by
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  have hp' := hp.trans_le hK'
  have h₁ := shift_average a b (fun i => phase (φ i)) hK (by simp)
  simp only [← phase_sub] at h₁
  have h₂ := sum_le_card_nsmul (Ico 1 K)
    (fun h => ‖∑ i ∈ Ico a (b-h), phase (φ (i+h) - φ i)‖) E hc
  rw [nsmul_eq_mul] at h₂
  have h₃ : ((Ico 1 K).card:ℝ) ≤ K := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ hE)
  apply (mul_le_mul_iff_left₀ hp).mp
  exact h₁.trans ((mul_le_mul (add_le_add hP hK')
    (mul_le_mul_of_nonneg_left (add_le_add hP h₄) (by norm_num))
    (by positivity) (by positivity)).trans_eq (by field_simp; ring))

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

def ProdSlow (f : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ X : ℕ in atTop, |f X| ≤ (X:ℝ)^r

theorem prod_nat_rpow_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun X : ℕ => (X:ℝ)^r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop

theorem prod_nat_log_atTop :
    Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

namespace ProdSlow

variable {f g : ℕ → ℝ}

theorem bound (hf : ProdSlow f) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℕ in atTop, f X ≤ (X:ℝ)^r :=
  (hf r hr).mono fun _ h => (le_abs_self _).trans h

theorem const (C : ℝ) : ProdSlow (fun _ => C) := fun _ hr =>
  (prod_nat_rpow_atTop hr).eventually (eventually_ge_atTop _)

theorem logarithm : ProdSlow (fun X => log (X:ℝ)) := by
  intro r hr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (isLittleO_log_rpow_atTop hr).eventuallyLE] with X h
  simpa only [norm_eq_abs, abs_of_nonneg (show 0 ≤ (X:ℝ)^r by positivity)] using h

theorem mul (hf : ProdSlow f) (hg : ProdSlow g) : ProdSlow (fun X => f X * g X) := by
  intro r hr
  filter_upwards [hf _ (half_pos hr), hg _ (half_pos hr), eventually_ge_atTop 1]
    with X h₁ h₂ hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  rw [abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq
    (by rw [← Real.rpow_add hx, add_halves])

theorem add (hf : ProdSlow f) (hg : ProdSlow g) : ProdSlow (fun X => f X + g X) := by
  intro r hr
  filter_upwards [hf _ (half_pos hr), hg _ (half_pos hr),
    (prod_nat_rpow_atTop (half_pos hr)).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with X h₁ h₂ h₃ hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  calc
    _ ≤ |f X| + |g X| := abs_add_le _ _
    _ ≤ 2 * (X:ℝ)^(r/2) := by linarith
    _ ≤ (X:ℝ)^(r/2) * (X:ℝ)^(r/2) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, add_halves]

end ProdSlow
end Erdos470.Elementary
end
end

/- ## HSlope -/
section
/-
# Derivative bounds under finite differences
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

/-- Existence of a chain of derivatives on the closed interval, with the last
derivative taking values between L and U. -/
def DB : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
| 0, f, a, b, L, U => ∀ x ∈ Set.Icc a b, L ≤ f x ∧ f x ≤ U
| k+1, f, a, b, L, U => ∃ g : ℝ → ℝ,
    (∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x) ∧ DB k g a b L U

namespace DB

variable {k : ℕ} {f : ℝ → ℝ} {a b L U x y : ℝ}

theorem slope (h : DB 1 f a b L U) (hl : a ≤ x) (hu : y ≤ b) (hxy : x ≤ y) :
    L * (y-x) ≤ f y - f x ∧ f y - f x ≤ U * (y-x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  rw [DB] at h
  obtain ⟨g,hg,hg'⟩ := h
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hl hu
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun z hz => (hg z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz => hg z (hsub (Set.Ioo_subset_Icc_self hz)))
  rw [DB] at hg'
  specialize hg' z (hsub (Set.Ioo_subset_Icc_self hz))
  rw [hz', le_div_iff₀ (sub_pos.mpr hxy), div_le_iff₀ (sub_pos.mpr hxy)] at hg'
  exact hg'

/-- A difference lowers the necessary derivative order by one. -/
theorem diff (h : DB (k+1) f a b L U) (t : ℝ) (ht : 0 ≤ t) :
    DB k (fun x => f (x+t) - f x) a (b-t) (L*t) (U*t) := by
  induction k generalizing f with
  | zero =>
    rw [DB]
    intro x hx
    simpa only [add_sub_cancel_left] using h.slope hx.1
      (show x+t ≤ b by linarith [hx.2]) (by linarith)
  | succ k ih =>
    rw [DB] at h ⊢
    obtain ⟨g,hg,hg'⟩ := h
    refine ⟨_,?_,ih hg'⟩
    intro x hx
    have hx₁ := hg (x+t) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hx₂ := hg x ⟨hx.1,by linarith [hx.2]⟩
    have hcomp : HasDerivAt (fun y => f (y+t)) (g (x+t)) x := by
      simpa only [Function.comp_def, mul_one] using
        (hx₁.comp x ((hasDerivAt_id' x).add_const t))
    exact hcomp.sub hx₂

theorem rise {i j : ℕ} (h : DB 2 f a b L U) (hl : a ≤ i) (hu : (j:ℝ) ≤ b)
    (hL : 0 ≤ L) (hU : 0 ≤ U) :
    Rise (Ico i j) (inc (fun n => f n)) L (U * (b-a)) := by
  have ho := h.diff 1 zero_le_one
  rw [mul_one, mul_one] at ho
  have hseg (p : ℕ) (hp : p ∈ Ico i j) (q : ℕ) (hq : q ∈ Ico i j) (hpq : p ≤ q) :
      L * ((q:ℝ)-p) ≤ inc (fun n => f n) q - inc (fun n => f n) p ∧
      inc (fun n => f n) q - inc (fun n => f n) p ≤ U * ((q:ℝ)-p) := by
    have hp₁ := hl.trans (Nat.cast_le.mpr (mem_Ico.mp hp).1)
    have hq₂ : (q:ℝ) ≤ b-1 := by
      have hj : (q:ℝ)+1 ≤ j := by exact_mod_cast (mem_Ico.mp hq).2
      linarith
    simpa only [inc, Nat.cast_add, Nat.cast_one] using
      ho.slope hp₁ hq₂ (Nat.cast_le.mpr hpq)
  constructor
  · intro p hp q hq hpq
    have hqp : (p:ℝ)+1 ≤ q := by exact_mod_cast hpq
    linarith [(hseg _ hp _ hq hpq.le).1, mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ (q:ℝ)-p by linarith) hL]
  · intro p hp q hq hpq
    have hp₁ := hl.trans (Nat.cast_le.mpr (mem_Ico.mp hp).1)
    have hq₁ := (Nat.cast_le.mpr (mem_Ico.mp hq).2.le).trans hu
    linarith [(hseg _ hp _ hq hpq).2, mul_le_mul_of_nonneg_left
      (sub_le_sub hq₁ hp₁) hU]

end DB

private theorem higher_inverse (k m : ℕ) (v a b : ℝ) (hv : 0 ≤ v) (ha : 0 < a) :
    DB k (fun x => (-1:ℝ)^k * v * (m.factorial : ℝ) / x^(m+1)) a b
      (v * ((m+k).factorial : ℝ) / b^(m+k+1)) (v * ((m+k).factorial : ℝ) / a^(m+k+1)) := by
  induction k generalizing m with
  | zero =>
    rw [DB]
    intro x hx
    have hx' := ha.trans_le hx.1
    simp only [pow_zero, one_mul, Nat.add_zero]
    exact ⟨div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hx'.le hx.2 _),
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ ha.le hx.1 _)⟩
  | succ k ih =>
    rw [DB]
    rw [show m+k.succ = (m+1)+k by omega]
    refine ⟨_,?_,ih (m+1)⟩
    intro x hx
    have hx' := ha.trans_le hx.1
    have hh := (((hasDerivAt_id' x).pow (m+1)).inv (by
      change x^(m+1) ≠ 0
      positivity)).const_mul ((-1:ℝ)^(k+1)*v*(m.factorial:ℝ))
    simp only [Pi.inv_apply, Pi.pow_apply, ← div_eq_mul_inv, Nat.add_sub_cancel] at hh
    convert hh using 1 <;> try rfl
    rw [Nat.factorial_succ, pow_succ (-1:ℝ), pow_succ x (m+1), pow_succ x m]
    push_cast
    field_simp

/-- Signed logarithm plus arbitrary linear phase. -/
theorem db_log (k : ℕ) (v t a b : ℝ) (hv : 0 ≤ v) (ha : 0 < a) :
    DB (k+2) (fun x => (-1:ℝ)^(k+1) * v * log x + t*x) a b
      (v * ((k+1).factorial : ℝ) / b^(k+2)) (v * ((k+1).factorial : ℝ) / a^(k+2)) := by
  rw [DB]
  refine ⟨fun x => (-1:ℝ)^(k+1)*v*x⁻¹ + t,?_,?_⟩
  · intro x hx
    have hh := (((hasDerivAt_log (ha.trans_le hx.1).ne').const_mul
      ((-1:ℝ)^(k+1)*v)).add ((hasDerivAt_id' x).const_mul t))
    rw [mul_one] at hh
    exact hh
  rw [DB]
  have hh := higher_inverse k 1 v a b hv ha
  rw [show 1+k = k+1 by omega] at hh
  refine ⟨_,?_,hh⟩
  intro x hx
  have hx' := ha.trans_le hx.1
  have h := (((hasDerivAt_id' x).inv hx'.ne').const_mul ((-1:ℝ)^(k+1)*v)).add_const t
  convert h using 1 <;> try rfl
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_succ (-1:ℝ)]
  ring

end Erdos470.Elementary
end
end

/- ## HHigher -/
section
/-
# Higher derivative savings

A parameter M controls the size of every shift. A smaller parameter W
records the saving that survives the repeated square roots.
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def derivConst : ℕ → ℝ → ℝ
  | 0, C => 22 + 11*C
  | k+1, C => √(4 * (2 + derivConst k C))

theorem derivConst_pos (k : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 < derivConst k C := by
  induction k with
  | zero => rw [derivConst]; positivity
  | succ k ih => rw [derivConst]; positivity

variable {P M W C D x y : ℝ} {i j : ℕ} {f : ℝ → ℝ}

private theorem base_bound (hP : 0 < P) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hW : 1 ≤ W) (hWM : W ≤ M)
    (hD : 0 < D) (hl : M ≤ P*D) (hu : D*M ≤ 1) :
    (2 + C*D^2*P) * (11 / D) ≤ derivConst 0 C * P / W := by
  have hw : 0 < W := by linarith
  have hm : 0 < M := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (mul_nonneg (derivConst_pos 0 hC).le hP.le) hw hWM)
  rw [derivConst]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ C*P*D by positivity)]

private theorem reverse_bound {S B : ℝ} (hP : 0 < P) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hW : 1 ≤ W) (hWM : W^2 ≤ M) (_hS : 0 ≤ S)
    (h : S^2 ≤ 4*P*(P/⌊M⌋₊ + B*P/W^2)) :
    S ≤ √(4*(2+B))*P/W := by
  have hw : 0 < W := by linarith
  have hm : (1:ℝ) ≤ ⌊M⌋₊ := by exact_mod_cast ((Nat.le_floor_iff (by linarith : 0 ≤ M)).mpr (by simpa using hM) : 1 ≤ ⌊M⌋₊)
  have h₀ : 0 < (⌊M⌋₊ : ℝ) := by linarith
  have hk : P / ⌊M⌋₊ ≤ 2*P/W^2 := by
    rw [div_le_div_iff₀ h₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left
      (show W^2 ≤ 2 * ⌊M⌋₊ by linarith [Nat.lt_floor_add_one M]) hP.le]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, mul_pow, sq_sqrt (by positivity)]
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add hk le_rfl)
    (by positivity)).trans_eq (by ring))

private theorem card_bound (hl : x ≤ i) (hu : (j:ℝ) ≤ y) (hxy : y-x ≤ P)
    (hP : 0 ≤ P) : ((Ico i j).card:ℝ) ≤ P := by
  rw [Nat.card_Ico]
  rcases le_total i j with hij | hij
  · rw [Nat.cast_sub hij]
    linarith
  · rwa [Nat.sub_eq_zero_of_le hij, Nat.cast_zero]

theorem higher_derivative (k : ℕ) (hM : 1 ≤ M) (hP : M ≤ P) (hC : 0 ≤ C)
    (hW : 1 ≤ W) (hWM : W^(2^k) ≤ M)
    (hD : 0 < D) (hl : M ≤ P*D) (hu : D*M^(k+1) ≤ 1)
    (hi : x ≤ i) (hj : (j:ℝ) ≤ y) (hxy : y-x ≤ P)
    (hf : DB (k+2) f x y (D^2) (C*D^2)) :
    ‖∑ n ∈ Ico i j, phase (f n)‖ ≤ derivConst k C * P / W := by
  have hp : 0 < P := by linarith
  have hm : 0 < M := by linarith
  have hw : 0 < W := by linarith
  induction k generalizing W D y j f with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero] at hWM hu
    have hD₁ : D ≤ 1 := (le_mul_of_one_le_right hD.le hM).trans hu
    have ho := hf.rise hi hj (sq_nonneg _) (by positivity)
    have hr : Rise (Ico i j) (inc (fun n => f n)) (D^2) (C*D^2*P) := by
      exact ⟨ho.lower,fun p hp q hq hpq => (ho.upper _ hp _ hq hpq).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (by positivity)))⟩
    have ha : Amp (Ico i j) (fun _ => 1) 1 0 := ⟨by simp,by simp⟩
    have h₀ := second_simple hD hD₁ (by positivity) zero_le_one le_rfl ha hr (card_bound hi hj hxy hp.le)
    simp only [one_mul,mul_one,mul_zero,zero_mul,add_zero] at h₀
    exact h₀.trans (base_bound hp hM hC hW hWM hD hl hu)
  | succ k ih =>
    have hK : 1 ≤ ⌊M⌋₊ := (Nat.le_floor_iff hm.le).mpr (by simpa using hM)
    have hK' := (Nat.floor_le hm.le).trans hP
    have hWM' : (W^2)^(2^k) ≤ M := by
      rw [← pow_mul, mul_comm 2, ← pow_succ]
      exact hWM
    have hW' : 1 ≤ W^2 := one_le_pow₀ hW
    have h₂ : W^2 ≤ M := (le_self_pow₀ hW' (by positivity : (2:ℕ)^k ≠ 0)).trans hWM'
    rw [derivConst]
    have hB := derivConst_pos k hC
    refine reverse_bound hp hM hB.le hW h₂ (norm_nonneg _) ?_
    refine shift_phase i j (fun n => f n) hK (card_bound hi hj hxy hp.le) hK'
      (by positivity) ?_
    intro h hh
    by_cases hsmall : h ≤ j
    · obtain ⟨hh₁,hh₂⟩ := mem_Ico.mp hh
      have h₁ : (1:ℝ) ≤ h := by exact_mod_cast hh₁
      have h₂' : (h:ℝ) ≤ M := (Nat.cast_le.mpr hh₂.le).trans (Nat.floor_le hm.le)
      have hs : 1 ≤ √(h:ℝ) := one_le_sqrt.mpr h₁
      have hl' : M ≤ P * (D * √(h:ℝ)) := hl.trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hD.le hs) hp.le)
      have hu' : (D * √(h:ℝ)) * M^(k+1) ≤ 1 := by
        have hsq : √(h:ℝ) ≤ M := by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) h)]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD.le)
          (by positivity)).trans ?_
        rw [mul_assoc, ← pow_succ']
        exact hu
      have hj' : ((j-h:ℕ):ℝ) ≤ y - h := by rw [Nat.cast_sub hsmall]; linarith
      have hhf := hf.diff h (Nat.cast_nonneg _)
      rw [mul_assoc C] at hhf
      have hd' : (D * √(h:ℝ))^2 = D^2*h := by rw [mul_pow,sq_sqrt (by positivity)]
      rw [← hd'] at hhf
      simpa only [Nat.cast_add] using ih hW' hWM' (mul_pos hD (by linarith)) hl' hu' hj'
        (by linarith : y-(h:ℝ)-x ≤ P) hhf (by positivity)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hsmall), Ico_eq_empty_of_le (Nat.zero_le _),
        sum_empty, norm_zero]
      positivity

end Erdos470.Elementary
end
end

/- ## HDyadic -/
section
/-
# Harmonic sums on dyadic ranges

A block with real endpoints (N,T] is written as a natural interval closed on
the left and open on the right. This permits both differencing and gluing.
-/
open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def cut (x : ℝ) : ℕ := ⌊x⌋₊+1
def block (x y : ℝ) := Ico (cut x) (cut y)

theorem cut_mono {x y : ℝ} (h : x ≤ y) : cut x ≤ cut y :=
  Nat.succ_le_succ (Nat.floor_mono h)

theorem lt_cut (x : ℝ) : x < (cut x : ℝ) := by
  rw [cut, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem cut_le {x : ℝ} (hx : 0 ≤ x) : (cut x : ℝ) ≤ x + 1 := by
  rw [cut, Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le hx) le_rfl

theorem mem_block {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ} :
    n ∈ block x y ↔ x < (n:ℝ) ∧ (n:ℝ) ≤ y := by
  rw [block, mem_Ico, cut, cut, Nat.lt_succ_iff, Nat.succ_le_iff, Nat.floor_lt hx,
    Nat.le_floor_iff hy]

theorem band_eq_block (X : ℕ) (a b : ℝ) : band X a b = block ((X:ℝ)^a) ((X:ℝ)^b) := by
  ext i
  simp only [band, block, mem_Ioc, mem_Ico, cut]
  omega

theorem dyadic_sum {F : ℕ → ℂ} {B C N T : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hN : 0 < N) (hT : N ≤ T)
    (H : ∀ D L, N ≤ D → D ≤ L → L ≤ T → L ≤ 2*D →
      ‖∑ n ∈ block D L, F n‖ ≤ B + C / D)
    (k : ℕ) (hk : T ≤ N * 2^k) :
    ‖∑ n ∈ block N T, F n‖ ≤ k*B + 2*C/N := by
  induction k generalizing N with
  | zero =>
    rw [pow_zero, mul_one] at hk
    rw [hk.antisymm hT, block, Ico_self, sum_empty, norm_zero]
    positivity
  | succ k ih =>
    by_cases h : T ≤ 2*N
    · refine (H N T le_rfl hT le_rfl h).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul, mul_div_assoc]
      linarith [show 0 ≤ (k:ℝ)*B by positivity, show 0 ≤ C/N by positivity]
    have h' := (lt_of_not_ge h).le
    have hn : N ≤ 2*N := by linarith
    have h₂ := ih (N := 2*N) (by positivity) h'
      (fun D L hd => H D L (hn.trans hd)) (by rw [pow_succ] at hk; linarith)
    have h₁ := H N (2*N) le_rfl hn h' le_rfl
    unfold block at *
    rw [← sum_Ico_consecutive F (cut_mono hn) (cut_mono h')]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [Nat.cast_succ]
    field_simp
    ring

theorem dyadic_sum_log {F : ℕ → ℂ} {B C N T : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hN : 1 ≤ N) (hT : N ≤ T)
    (H : ∀ D L, N ≤ D → D ≤ L → L ≤ T → L ≤ 2*D →
      ‖∑ n ∈ block D L, F n‖ ≤ B + C / D) :
    ‖∑ n ∈ block N T, F n‖ ≤ (1 + log T / log 2)*B + 2*C/N := by
  have ht : 1 ≤ T := hN.trans hT
  have htp : 0 < T := by linarith
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  let k := cut (log T / log 2)
  have hkk : log T < k * log 2 := (div_lt_iff₀ hl).mp (lt_cut _)
  have hk : T ≤ N * 2^k := by
    rw [← log_pow] at hkk
    exact ((log_lt_log_iff htp (by positivity)).mp hkk).le.trans
      (le_mul_of_one_le_left (by positivity) hN)
  refine (dyadic_sum hB hC (by linarith : 0 < N) hT H k hk).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((cut_le (div_nonneg (log_nonneg ht) hl.le)).trans_eq (add_comm _ _)) hB) le_rfl

end Erdos470.Elementary
end
end

/- ## HLog -/
section
/-
# Power savings for the logarithmic phase

The order of the derivative can change with the block and the frequency.
The induction uses overlapping ranges of validity on consecutive orders.
-/
open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

theorem pow_eventually (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, C ≤ (X:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

private theorem log_higher (k : ℕ) {v Y N W M : ℝ} (t : ℝ)
    (hN : 1 ≤ N) (hY : 1 ≤ Y) (hYN : Y ≤ N)
    (hW : 1 ≤ W) (hWM : W^(2^k) = M)
    (hlo : 3^(k+2) * M^2 ≤ Y) (hhi : ((k+1).factorial:ℝ) * (M^(k+1))^2 ≤ Y)
    (hl : Y*N^k ≤ v) (hu : v*Y ≤ N^(k+2))
    {i j : ℕ} (hi : N ≤ i) (hj : (j:ℝ) ≤ 3*N) :
    ‖∑ n ∈ Ico i j, phase ((-1:ℝ)^(k+1) * v * log (n:ℝ) + t*n)‖ ≤
      derivConst k (3^(k+2)) * (2*N) / W := by
  have hM : 1 ≤ M := hWM ▸ one_le_pow₀ hW
  have hm : 0 < M := by linarith
  have hn : 0 < N := by linarith
  have hy : 0 < Y := by linarith
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hl
  have hc : (1:ℝ) ≤ 3^(k+2) := one_le_pow₀ (by norm_num)
  have hf : (1:ℝ) ≤ (k+1).factorial := by exact_mod_cast Nat.factorial_pos (k+1)
  have hf' : (0:ℝ) < (k+1).factorial := by linarith
  let D := √(v * ((k+1).factorial:ℝ) / (3*N)^(k+2))
  have hd : 0 < D := by unfold D; positivity
  have he : D^2 = v * ((k+1).factorial:ℝ) / (3*N)^(k+2) := sq_sqrt (by positivity)
  have hMN : M ≤ N := (le_self_pow₀ hM (show (2:ℕ) ≠ 0 by decide)).trans
    ((le_mul_of_one_le_left (sq_nonneg M) hc).trans (hlo.trans hYN))
  have h₁ : M ≤ N*D := by
    rw [← sq_le_sq₀ hm.le (by positivity), mul_pow, he, mul_pow, ← mul_div_assoc,
      le_div_iff₀ (by positivity), pow_add N]
    calc
      _ = ((3:ℝ)^(k+2) * M^2) * N^k * N^2 := by ring
      _ ≤ Y * N^k * N^2 := by gcongr
      _ ≤ v * N^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg N)
      _ ≤ _ := (le_mul_of_one_le_right (show 0 ≤ v*N^2 by positivity) hf).trans_eq (by ring)
  have h₂ : D*M^(k+1) ≤ 1 := by
    rw [← sq_le_sq₀ (by positivity) zero_le_one, mul_pow, he, mul_pow, div_mul_eq_mul_div,
      one_pow, div_le_iff₀ (by positivity), one_mul]
    calc
      _ = v * (((k+1).factorial:ℝ) * (M^(k+1))^2) := by ring
      _ ≤ v*Y := mul_le_mul_of_nonneg_left hhi hv.le
      _ ≤ _ := hu.trans (le_mul_of_one_le_left (by positivity) hc)
  have h₃ : 3^(k+2) * D^2 = v * ((k+1).factorial:ℝ) / N^(k+2) := by
    rw [he, mul_pow]
    field_simp
  refine higher_derivative (f := fun x => (-1:ℝ)^(k+1)*v*log x + t*x)
    (C := 3^(k+2)) (D := D) (i := i) (j := j) k hM (show M ≤ 2*N by linarith) (by positivity) hW hWM.le
    hd (h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)) h₂ hi hj (by linarith) ?_
  rw [h₃, he]
  exact db_log k v t N (3*N) hv.le hn

theorem phase_sum_neg {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ‖∑ i ∈ s, phase (-f i)‖ = ‖∑ i ∈ s, phase (f i)‖ := by
  simp only [phase_neg, ← map_sum, Complex.norm_conj]

theorem log_sum_neg (s : Finset ℕ) (v t : ℝ) :
    ‖∑ i ∈ s, phase (-v * log (i:ℝ) + -t * i)‖ =
    ‖∑ i ∈ s, phase (v * log (i:ℝ) + t * i)‖ := by
  simpa only [neg_mul, neg_add] using phase_sum_neg s (fun i => v * log (i:ℝ) + t*i)

private theorem log_higher_sign (k : ℕ) {v Y N W M : ℝ} (t : ℝ)
    (hN : 1 ≤ N) (hY : 1 ≤ Y) (hYN : Y ≤ N)
    (hW : 1 ≤ W) (hWM : W^(2^k) = M)
    (hlo : 3^(k+2) * M^2 ≤ Y) (hhi : ((k+1).factorial:ℝ) * (M^(k+1))^2 ≤ Y)
    (hl : Y*N^k ≤ v) (hu : v*Y ≤ N^(k+2))
    {i j : ℕ} (hi : N ≤ i) (hj : (j:ℝ) ≤ 3*N) :
    ‖∑ n ∈ Ico i j, phase (v * log (n:ℝ) + t*n)‖ ≤
      derivConst k (3^(k+2)) * (2*N) / W := by
  have hs : ((-1:ℝ)^(k+1))^2 = 1 := by rw [← pow_mul, pow_mul']; simp
  rcases sq_eq_one_iff.mp hs with h | h
  · simpa only [h,one_mul] using log_higher k t hN hY hYN hW hWM hlo hhi hl hu hi hj
  · rw [← log_sum_neg _ v t]
    simpa only [h,neg_one_mul] using log_higher k (-t) hN hY hYN hW hWM hlo hhi hl hu hi hj

def LogSaved (X : ℕ) (N v κ : ℝ) : Prop :=
  ∀ (i j : ℕ), N ≤ i → (j:ℝ) ≤ 3*N → ∀ t : ℝ,
    ‖∑ n ∈ Ico i j, phase (v * log (n:ℝ) + t*n)‖ ≤ N / (X:ℝ)^κ

theorem LogSaved.mono {X : ℕ} {N v κ w : ℝ} (h : LogSaved X N v κ)
    (hx : (1:ℝ) ≤ X) (hn : 0 ≤ N) (hw : w ≤ κ) : LogSaved X N v w := by
  have hp : 0 < (X:ℝ) := by linarith
  exact fun i j hi hj t => (h i j hi hj t).trans (div_le_div_of_nonneg_left hn
    (by positivity) (rpow_le_rpow_of_exponent_le hx hw))

theorem LogSaved.of_abs {X : ℕ} {N v κ : ℝ} (h : LogSaved X N |v| κ) : LogSaved X N v κ := by
  intro i j hi hj t
  rcases le_total 0 v with hv | hv
  · simpa only [abs_of_nonneg hv] using h i j hi hj t
  · rw [← log_sum_neg _ v t]
    simpa only [abs_of_nonpos hv] using h i j hi hj (-t)

private theorem log_order (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop, ∀ N v : ℝ, (X:ℝ)^α ≤ N →
      (X:ℝ)^α*N^k ≤ v → v*(X:ℝ)^α ≤ N^(k+2) → LogSaved X N v κ := by
  let κ := α / (8 * ((k:ℝ)+1) * 2^k)
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hk,?_⟩
  filter_upwards [pow_eventually (3^(k+2)) (half_pos hα),
    pow_eventually ((k+1).factorial:ℝ) (half_pos hα),
    pow_eventually (2 * derivConst k (3^(k+2))) hk,
    eventually_ge_atTop 1] with X hl hu hc hx
  have hx₁ : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hxp : 0 < (X:ℝ) := by linarith
  let W := (X:ℝ)^(2*κ)
  let M := W^(2^k)
  have hw : 1 ≤ W := one_le_rpow hx₁ (by positivity)
  have hm : 1 ≤ M := one_le_pow₀ hw
  have he : (M^(k+1))^2 = (X:ℝ)^(α/2) := by
    unfold M W
    rw [← rpow_mul_natCast hxp.le, ← rpow_mul_natCast hxp.le, ← rpow_mul_natCast hxp.le]
    congr 1
    push_cast
    unfold κ
    field_simp
    ring
  have hm₂ : M^2 ≤ (X:ℝ)^(α/2) := by
    rw [← he]
    exact pow_le_pow_left₀ (by linarith) (le_self_pow₀ hm (by omega)) _
  have he' : (X:ℝ)^(α/2) * (X:ℝ)^(α/2) = (X:ℝ)^α := by
    rw [← rpow_add hxp, add_halves]
  have hlo : 3^(k+2) * M^2 ≤ (X:ℝ)^α :=
    (mul_le_mul hl hm₂ (sq_nonneg _) (by positivity)).trans_eq he'
  have hhi : ((k+1).factorial:ℝ) * (M^(k+1))^2 ≤ (X:ℝ)^α :=
    (mul_le_mul hu he.le (sq_nonneg _) (by positivity)).trans_eq he'
  intro N v hN hv hv' i j hi hj t
  have hy := one_le_rpow hx₁ hα.le
  have hn := hy.trans hN
  refine (log_higher_sign k t hn hy hN hw (show W^(2^k) = M by rfl)
    hlo hhi hv hv' hi hj).trans ?_
  have hw' : W = (X:ℝ)^κ * (X:ℝ)^κ := by unfold W; rw [two_mul, rpow_add hxp]
  rw [hw', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hc
    (show 0 ≤ N * (X:ℝ)^κ from mul_nonneg (by linarith) (by positivity))]

private theorem log_orders (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop, ∀ N v : ℝ, ((X:ℝ)^α)^2 ≤ N →
      (X:ℝ)^α ≤ v → v*(X:ℝ)^α ≤ N^(k+2) → LogSaved X N v κ := by
  induction k with
  | zero =>
    obtain ⟨κ,hκ,h⟩ := log_order 0 hα
    refine ⟨κ,hκ,?_⟩
    filter_upwards [h,eventually_ge_atTop 1] with X h hx
    intro N v hN hv hv'
    have hy := one_le_rpow (show (1:ℝ) ≤ X by exact_mod_cast hx) hα.le
    exact h N v ((le_self_pow₀ hy (by decide : (2:ℕ) ≠ 0)).trans hN)
      (by simpa using hv) hv'
  | succ k ih =>
    obtain ⟨κ,hκ,h⟩ := log_order (k+1) hα
    obtain ⟨w,hw,h'⟩ := ih
    refine ⟨min κ w, lt_min hκ hw, ?_⟩
    filter_upwards [h,h',eventually_ge_atTop 1] with X h h' hx
    intro N v hN hv hv'
    have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
    have hy := one_le_rpow hx' hα.le
    have hN' := (le_self_pow₀ hy (by decide : (2:ℕ) ≠ 0)).trans hN
    have hn : 0 ≤ N := by linarith
    rcases le_total (v*(X:ℝ)^α) (N^(k+2)) with hsmall | hlarge
    · exact (h' N v hN hv hsmall).mono hx' hn (min_le_right _ _)
    have h₁ : (X:ℝ)^α * N^(k+1) ≤ v := by
      apply (mul_le_mul_iff_left₀ (by linarith : 0 < (X:ℝ)^α)).mp
      calc
        _ = N^(k+1) * ((X:ℝ)^α)^2 := by ring
        _ ≤ N^(k+1)*N := mul_le_mul_of_nonneg_left hN (by positivity)
        _ = N^(k+2) := (pow_succ _ _).symm
        _ ≤ _ := hlarge
    exact (h N v hN' h₁ hv').mono hx' hn (min_le_left _ _)

/-- The power saving (7) with an arbitrary additive twist. -/
theorem log_saved {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop, ∀ N v : ℝ, (X:ℝ)^a ≤ N →
      (X:ℝ)^b ≤ |v| → |v| ≤ (X:ℝ)^C → LogSaved X N v κ := by
  let α := min b (a/2)
  have hα : 0 < α := lt_min hb (half_pos ha)
  obtain ⟨k,hk⟩ := exists_nat_gt ((C+α)/a)
  obtain ⟨κ,hκ,h⟩ := log_orders k hα
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X h hx
  intro N v hN hv hv'
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  apply LogSaved.of_abs
  apply h N |v|
  · rw [← rpow_mul_natCast hp.le]
    exact (rpow_le_rpow_of_exponent_le hx'
      (by norm_num; linarith [show α ≤ a/2 from min_le_right _ _])).trans hN
  · exact (rpow_le_rpow_of_exponent_le hx' (show α ≤ b from min_le_left _ _)).trans hv
  · calc
      _ ≤ (X:ℝ)^C * (X:ℝ)^α := mul_le_mul_of_nonneg_right hv' (by positivity)
      _ = (X:ℝ)^(C+α) := (rpow_add hp _ _).symm
      _ ≤ (X:ℝ)^(a*((k+2:ℕ):ℝ)) := rpow_le_rpow_of_exponent_le hx' (by
        push_cast
        linarith [(div_lt_iff₀ ha).mp hk])
      _ = ((X:ℝ)^a)^(k+2) := rpow_mul_natCast hp.le _ _
      _ ≤ N^(k+2) := pow_le_pow_left₀ (by positivity) hN _

end Erdos470.Elementary
end
end

/- ## DftEnergy -/
section
/-
# Normalized finite Fourier identities

These bounds use only finite sums. The correlation below conjugates the
second factor. Its normalized squared norm is a sum of products of the
two Fourier energies.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N]

/-- Normalized Fourier inversion. -/
theorem inversion (f : ZMod N → ℂ) (t : ZMod N) :
    f t = ∑ k : ZMod N, ZMod.stdAddChar (k*t) * hat f k := by
  have h := ZMod.invDFT_apply (ZMod.dft f) t
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, hat]
  ring

/- ## Discrete differences -/

theorem norm_hat_le (f : ZMod N → ℂ) (k : ZMod N) :
    ‖hat f k‖ ≤ (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖f t‖ := by
  rw [hat_apply, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul, norm_stdAddChar, one_mul])

end PrimeReduction.Cyclic
end
end

/- ## HTwist -/
section
/-
# Uniform periodic multipliers
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

/-- A q-periodic complex multiplier bounded by one. -/
structure Twist (q : ℕ) (ξ : ℕ → ℂ) : Prop where
  bound : ∀ i, ‖ξ i‖ ≤ 1
  congr : ∀ i j, i % q = j % q → ξ i = ξ j

namespace Twist
variable {q : ℕ} {ξ ζ : ℕ → ℂ}

theorem const {z : ℂ} (hz : ‖z‖ ≤ 1) (q : ℕ) : Twist q (fun _ => z) :=
  ⟨fun _ => hz,fun _ _ _ => rfl⟩

theorem one (q : ℕ) : Twist q (fun _ => 1) := const (by simp) q

theorem mul (h : Twist q ξ) (h' : Twist q ζ) : Twist q (fun i => ξ i * ζ i) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rw [norm_mul]
    exact mul_le_one₀ (h.bound i) (norm_nonneg _) (h'.bound i)
  · rw [h.congr i j hij,h'.congr i j hij]

theorem scale (h : Twist q ξ) (m : ℕ) : Twist q (fun i => ξ (m*i)) := by
  refine ⟨fun i => h.bound _,fun i j hij => h.congr _ _ ?_⟩
  rw [Nat.mul_mod, Nat.mul_mod m j, hij]

theorem pow (h : Twist q ξ) (k : ℕ) : Twist q (fun i => ξ i ^ k) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (h.bound i)
  · rw [h.congr i j hij]

theorem adjoint (h : Twist q ξ) : Twist q (fun i => conj (ξ i)) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rw [Complex.norm_conj]; exact h.bound i
  · rw [h.congr i j hij]

theorem of_mod (h : Twist q ξ) (i : ℕ) : ξ (i % q) = ξ i :=
  h.congr _ _ (Nat.mod_mod _ _)

theorem modq (h : Twist q ξ) (i : ℕ) : ξ (i + q) = ξ i :=
  h.congr _ _ (Nat.add_mod_right _ _)

theorem additive [NeZero q] (h : Twist q ξ) :
    ∃ H : ZMod q → ℂ, (∀ r, ‖H r‖ ≤ 1) ∧ ∀ n : ℕ,
      ξ n = ∑ r : ZMod q, H r * phase (((r.val:ℝ)/q) * n) := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  let f := fun r : ZMod q => ξ r.val
  refine ⟨hat f,fun r => ?_,fun n => ?_⟩
  · have hp : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    refine (norm_hat_le f r).trans ?_
    have hs := sum_le_card_nsmul univ (fun a : ZMod q => ‖f a‖) 1 (fun a _ => h.bound _)
    rw [card_univ, ZMod.card,nsmul_eq_mul,mul_one] at hs
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (q:ℝ)⁻¹)).trans_eq
      (inv_mul_cancel₀ hp)
  · have he : ξ n = f (n:ZMod q) := by simp [f,ZMod.val_natCast,h.of_mod]
    rw [he, inversion f (n:ZMod q)]
    refine sum_congr rfl (fun r _ => ?_)
    have hr : ZMod.stdAddChar (r*(n:ZMod q)) = phase (((r.val:ℝ)/q) * n) := by
      rw [show r*(n:ZMod q) = ((r.val*n:ℕ):ZMod q) by
        rw [Nat.cast_mul,ZMod.natCast_zmod_val], stdAddChar_nat, Nat.cast_mul]
      congr 1
      ring
    rw [hr,mul_comm]

end Twist

theorem LogSaved.twist {X q : ℕ} {N v κ : ℝ} (h : LogSaved X N v κ)
    (hq : 0 < q) {ξ : ℕ → ℂ} (hξ : Twist q ξ)
    {i j : ℕ} (hi : N ≤ i) (hj : (j:ℝ) ≤ 3*N) :
    ‖∑ n ∈ Ico i j, ξ n * phase (v * log (n:ℝ))‖ ≤ q * (N / (X:ℝ)^κ) := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨H,hH,hF⟩ := hξ.additive
  have he : (∑ n ∈ Ico i j, ξ n * phase (v * log (n:ℝ))) =
      ∑ r : ZMod q, H r *
        ∑ n ∈ Ico i j, phase (v * log (n:ℝ) + ((r.val:ℝ)/q) * n) := by
    simp only [hF, sum_mul, mul_sum, phase_add]
    rw [sum_comm]
    exact sum_congr rfl (fun r _ => sum_congr rfl (fun n _ => by ring))
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul, card_univ, ZMod.card] using sum_le_card_nsmul univ
    (fun r : ZMod q => ‖H r *
      ∑ n ∈ Ico i j, phase (v * log (n:ℝ) + ((r.val:ℝ)/q) * n)‖)
    (N/(X:ℝ)^κ) (fun r _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hH _)).trans (h _ _ hi hj _))

end Erdos470.Elementary
end
end

/- ## HAbel -/
section
/-
# Summation by parts and harmonic weights
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {a b : ℕ} {A : ℝ}

/-- Variation majorant formulation of summation by parts. -/
theorem abel_bound (z w : ℕ → ℂ) (T : ℕ → ℝ) (hab : a ≤ b) (hA : 0 ≤ A)
    (hz : ∀ j ∈ Icc a b, ‖∑ i ∈ Ico a j, z i‖ ≤ A)
    (hb : ‖w b‖ ≤ T b)
    (hw : ∀ i ∈ Ico a b, ‖w i - w (i+1)‖ ≤ T i - T (i+1)) :
    ‖∑ i ∈ Ico a b, z i * w i‖ ≤ A * T a := by
  let S (j : ℕ) := ∑ i ∈ Ico a j, z i
  have he : (∑ i ∈ Ico a b, z i * w i) = S b * w b +
      ∑ i ∈ Ico a b, S (i+1) * (w i - w (i+1)) := by
    have h := sum_Ico_sub (fun i => S i * w i) hab
    rw [show S a = 0 by simp [S],zero_mul,sub_zero] at h
    rw [← h, ← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    have hS : S (i+1) = S i + z i := sum_Ico_succ_top (mem_Ico.mp hi).1 z
    rw [hS]
    ring
  rw [he]
  have hu : ‖S b * w b‖ ≤ A * T b := by
    rw [norm_mul]
    exact mul_le_mul (hz _ (mem_Icc.mpr ⟨hab,le_rfl⟩)) hb (norm_nonneg _) hA
  have hv : ‖∑ i ∈ Ico a b, S (i+1) * (w i - w (i+1))‖ ≤
      ∑ i ∈ Ico a b, A * (T i - T (i+1)) := by
    refine norm_sum_le_of_le _ (fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_mul (hz _ (mem_Icc.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)))
      (hw _ hi) (norm_nonneg _) hA
  refine (norm_add_le _ _).trans ((add_le_add hu hv).trans_eq ?_)
  have ht := sum_Ico_sub (fun i => -T i) hab
  simp only [neg_sub_neg] at ht
  rw [← mul_sum,ht]
  ring

theorem reciprocal_step {i : ℕ} (hi : 0 < i) :
    ‖(i:ℂ)⁻¹ - ((i+1:ℕ):ℂ)⁻¹‖ = (i:ℝ)⁻¹ - ((i+1:ℕ):ℝ)⁻¹ := by
  have hp : (0:ℝ) < i := by exact_mod_cast hi
  have hq : (i:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ _
  have hr := (inv_le_inv₀ (hp.trans_le hq) hp).mpr hq
  rw [← abs_of_nonneg (sub_nonneg.mpr hr), ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rfl

theorem abel_reciprocal (z : ℕ → ℂ) (hab : a ≤ b) (ha : 0 < a) (hA : 0 ≤ A)
    (hz : ∀ j ∈ Icc a b, ‖∑ i ∈ Ico a j, z i‖ ≤ A) :
    ‖∑ i ∈ Ico a b, z i / i‖ ≤ A / a := by
  simp only [div_eq_mul_inv]
  exact abel_bound z (fun i => (i:ℂ)⁻¹) (fun i => (i:ℝ)⁻¹) hab hA hz
    (by rw [norm_inv, Complex.norm_natCast]) (fun i hi =>
      (reciprocal_step (ha.trans_le (mem_Ico.mp hi).1)).le)

theorem LogSaved.twist_block {X q : ℕ} {N T v κ : ℝ} (h : LogSaved X N v κ)
    (hq : 0 < q) {ξ : ℕ → ℂ} (hξ : Twist q ξ) (hX : 1 ≤ X)
    (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N) :
    ‖∑ n ∈ block N T, ξ n * phase (v * log (n:ℝ)) / n‖ ≤ q / (X:ℝ)^κ := by
  have hn : 0 < N := by linarith
  have hp : 0 < (X:ℝ) := by exact_mod_cast hX
  have hcut := hn.trans (lt_cut N)
  have hbound (j : ℕ) (hj : j ∈ Icc (cut N) (cut T)) :
      ‖∑ n ∈ Ico (cut N) j, ξ n * phase (v * log (n:ℝ))‖ ≤ q * (N / (X:ℝ)^κ) :=
    h.twist hq hξ (lt_cut N).le
      ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (by linarith [cut_le (hn.le.trans hT)]))
  exact (abel_reciprocal _ (cut_mono hT) (Nat.cast_pos.mp hcut) (by positivity) hbound).trans
    ((div_le_div_of_nonneg_left (by positivity) hn (lt_cut N).le).trans_eq (by field_simp))

theorem log_harmonic_saved {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop, ∀ N T v : ℝ, (X:ℝ)^a ≤ N → N ≤ T →
      (X:ℝ)^b ≤ |v| → |v| ≤ (X:ℝ)^C → ∀ q : ℕ, 0 < q → ∀ ξ : ℕ → ℂ, Twist q ξ →
      ‖∑ n ∈ block N T, ξ n * phase (v * log (n:ℝ)) / n‖ ≤
        (1 + log T/log 2) * (q / (X:ℝ)^κ) := by
  obtain ⟨κ,hκ,h⟩ := log_saved ha hb C
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X h hX
  intro N T v hN hT hv hv' q hq ξ hξ
  have hn := (one_le_rpow (show (1:ℝ) ≤ X by exact_mod_cast hX) ha.le).trans hN
  simpa only [mul_zero,zero_div,add_zero] using dyadic_sum_log
    (F := fun n => ξ n * phase (v * log (n:ℝ)) / n)
    (B := q/(X:ℝ)^κ) (C := 0) (by positivity) le_rfl hn hT (by
      intro D L hd hl _ hu
      rw [zero_div,add_zero]
      exact (h _ _ (hN.trans hd) hv hv').twist_block hq hξ hX (hn.trans hd) hl hu)

end Erdos470.Elementary
end
end

/- ## HDivisor -/
section
/-
# Expansion of divisor sums and bounded upper coefficients
-/
open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

/-- The upper coefficients in Brun's construction can be chosen bounded by one. -/
theorem bounded_weights (A : ℝ) (hA : 1 ≤ A) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ {z L R : ℕ}, 2 ≤ z → L₀ ≤ L → z^(20*L) ≤ R →
      ∃ c v, Weights z L R A c v ∧ ∀ d, |c d| ≤ 1 := by
  let L₀ := ⌈40+16*exp A⌉₊
  have hL : 40+16*exp A ≤ L₀ := Nat.le_ceil _
  have hpos : 1 ≤ L₀ := by
    have hr : (1:ℝ) ≤ L₀ := by linarith [exp_pos A]
    exact_mod_cast hr
  refine ⟨L₀,hpos,?_⟩
  intro z L R hz hl hr
  have hL' := hL.trans (Nat.cast_le.mpr hl)
  obtain ⟨u,v,h⟩ := Brun.pack (by omega : 1 ≤ z) hA hL'
  refine ⟨_,_,h.weights hz (hpos.trans hl) hA hr,?_⟩
  intro d
  by_cases hd : d ∈ Brun.codes z.primesLE
  · obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    have hs := mem_powerset.mp hS
    rw [Brun.encode_rad (Brun.primeSet_primesLE z) hs]
    exact h.sizeU _ hs
  · rw [Brun.encode, if_neg hd, abs_zero]
    exact zero_le_one

variable {N T : ℝ} {d R : ℕ}

theorem block_dvd (hN : 0 ≤ N) (hT : 0 ≤ T) (hd : 0 < d) (F : ℕ → ℂ) :
    (∑ n ∈ block N T with d ∣ n, F n) = ∑ m ∈ block (N/d) (T/d), F (d*m) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  symm
  refine sum_bij (fun m _ => d*m) ?_ ?_ ?_ (by intros; rfl)
  · intro m hm
    obtain ⟨hm₁,hm₂⟩ := (mem_block (div_nonneg hN hd'.le) (div_nonneg hT hd'.le)).mp hm
    refine mem_filter.mpr ⟨(mem_block hN hT).mpr ?_, dvd_mul_right _ _⟩
    rw [Nat.cast_mul, mul_comm]
    exact ⟨(div_lt_iff₀ hd').mp hm₁, (le_div_iff₀ hd').mp hm₂⟩
  · exact fun i _ j _ e => Nat.eq_of_mul_eq_mul_left hd e
  · intro n hn
    obtain ⟨hn,⟨m,rfl⟩⟩ := mem_filter.mp hn
    refine ⟨m, (mem_block (div_nonneg hN hd'.le) (div_nonneg hT hd'.le)).mpr ?_,rfl⟩
    rw [div_lt_iff₀ hd', le_div_iff₀ hd',mul_comm]
    simpa only [Nat.cast_mul] using (mem_block hN hT).mp hn

theorem divisor_expand (hN : 0 ≤ N) (hT : 0 ≤ T) (R : ℕ) (c : ℕ → ℝ) (F : ℕ → ℂ) :
    (∑ n ∈ block N T, (divisorSum R c n:ℂ) * F n) =
      ∑ d ∈ Icc 1 R, (c d:ℂ) * ∑ m ∈ block (N/d) (T/d), F (d*m) := by
  simp only [divisorSum, sum_filter, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← block_dvd hN hT (mem_Icc.mp hd).1 F, sum_filter, mul_sum]
  refine sum_congr rfl (fun n _ => ?_)
  split <;> simp

/-- Harmonic test function in turns. -/
def signal (u : ℝ) (n : ℕ) : ℂ := phase (u * log (n:ℝ)) / n

theorem signal_mul (u : ℝ) (m n : ℕ) : signal u (m*n) = signal u m * signal u n := by
  by_cases hm : m = 0
  · simp [hm, signal]
  by_cases hn : n = 0
  · simp [hn, signal]
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [signal,signal,signal,Nat.cast_mul,Nat.cast_mul,log_mul hm' hn',mul_add,phase_add,
    div_mul_div_comm]

@[simp] theorem norm_signal (u : ℝ) (n : ℕ) : ‖signal u n‖ = (n:ℝ)⁻¹ := by
  rw [signal,norm_div,norm_phase,Complex.norm_natCast,one_div]

def sieveSum (N T : ℝ) (R : ℕ) (c : ℕ → ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ block N T, (divisorSum R c n:ℂ) * (ξ n * signal u n)

theorem sieve_expand (hN : 0 ≤ N) (hT : 0 ≤ T) (R : ℕ)
    (c : ℕ → ℝ) (ξ : ℕ → ℂ) (u : ℝ) :
    sieveSum N T R c ξ u =
      ∑ d ∈ Icc 1 R, (c d:ℂ) * signal u d *
        ∑ m ∈ block (N/d) (T/d), ξ (d*m) * phase (u * log (m:ℝ)) / m := by
  rw [sieveSum, divisor_expand hN hT]
  refine sum_congr rfl (fun d _ => ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl (fun m _ => ?_)
  rw [signal_mul]
  unfold signal
  ring

theorem reciprocal_upto {T : ℝ} (hT : 1 ≤ T) (hR : (R:ℝ) ≤ T) :
    (∑ d ∈ Icc 1 R, (d:ℝ)⁻¹) ≤ 1 + log T := by
  have h := separated_reciprocals (Icc 1 R) (f := fun d => (d:ℝ))
    (d := 1) zero_lt_one zero_lt_one hT
    (fun i hi => ⟨by exact_mod_cast (mem_Icc.mp hi).1,
      (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans hR⟩)
    (fun i _ j _ hij => by exact_mod_cast hij)
  simpa using h

theorem sieve_high {a : ℝ} (ha : 0 < a) (b C : ℝ) {q : ℕ} (hq : 0 < q) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop,
      ∀ N T : ℝ, (X:ℝ)^a ≤ N → N ≤ T → T ≤ (X:ℝ)^b →
      ∀ R : ℕ, (R:ℝ) ≤ (X:ℝ)^(a/3) → ∀ c : ℕ → ℝ, (∀ d, |c d| ≤ 1) →
      ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, (X:ℝ)^(a/3) ≤ |u| → |u| ≤ (X:ℝ)^C →
        ‖sieveSum N T R c ξ u‖ ≤ (X:ℝ)^(-κ) := by
  have h₃ : 0 < a/3 := by positivity
  obtain ⟨κ,hκ,h⟩ := log_harmonic_saved h₃ h₃ C
  have hs : ProdSlow (fun X =>
      (1 + b * log (X:ℝ)) * ((1 + b * log (X:ℝ) / log 2) * (q:ℝ))) := by
    have hs := (ProdSlow.const b).mul ProdSlow.logarithm
    exact ((ProdSlow.const 1).add hs).mul (((ProdSlow.const 1).add (by
      simpa only [div_eq_mul_inv] using hs.mul (ProdSlow.const (log 2)⁻¹))).mul (ProdSlow.const _))
  refine ⟨κ/2,half_pos hκ,?_⟩
  filter_upwards [h,hs.bound (half_pos hκ),eventually_ge_atTop 1] with X h hs hx
  intro N T hN hT hTX R hR c hc ξ hξ u hu hu'
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have hn := (one_le_rpow hx' ha.le).trans hN
  have ht := hn.trans hT
  have ht' := ht.trans hTX
  have hU := (rpow_le_rpow_of_exponent_le hx' (show a/3 ≤ a by linarith)).trans hN
  have hRT := (hR.trans hU).trans hT
  have hlog : 0 ≤ b * log (X:ℝ) := by rw [← log_rpow hp]; exact log_nonneg ht'
  let B := (1 + b * log (X:ℝ) / log 2) * (q / (X:ℝ)^κ)
  have hB : 0 ≤ B := by unfold B; positivity
  rw [sieve_expand (by linarith : 0 ≤ N) (by linarith : 0 ≤ T)]
  have hb : ∀ d ∈ Icc 1 R,
      ‖(c d:ℂ) * signal u d *
          ∑ m ∈ block (N/d) (T/d), ξ (d*m) * phase (u*log (m:ℝ)) / m‖ ≤ (d:ℝ)⁻¹ * B := by
    intro d hd
    have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    have hd' : (0:ℝ) < d := by linarith
    have hdR := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans hR
    have hnd : (X:ℝ)^(a/3) ≤ N/d := by
      rw [le_div_iff₀ hd']
      exact (mul_le_mul_of_nonneg_left hdR (by positivity)).trans
        ((rpow_add hp _ _).symm.le.trans ((rpow_le_rpow_of_exponent_le hx'
          (by linarith : a/3+a/3 ≤ a)).trans hN))
    have htd : log (T/d) ≤ b*log (X:ℝ) := by
      rw [← log_rpow hp]
      exact log_le_log (div_pos (by linarith) hd')
        ((div_le_self (by linarith) hd₁).trans hTX)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_signal]
    refine mul_le_mul (mul_le_of_le_one_left (by positivity) (hc d)) ?_
      (norm_nonneg _) (by positivity)
    exact (h _ _ u hnd (div_le_div_of_nonneg_right hT hd'.le) hu hu' q hq _
      (hξ.scale d)).trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (div_le_div_of_nonneg_right htd (by positivity))) (by positivity))
  refine (norm_sum_le_of_le _ hb).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (reciprocal_upto ht' (hRT.trans hTX)) hB).trans ?_
  rw [log_rpow hp]
  have hfinal := div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (X:ℝ)^κ)
  rw [← rpow_sub hp, show κ/2-κ = -(κ/2) by ring] at hfinal
  exact le_trans (le_of_eq (by unfold B; ring)) hfinal

end Erdos470.Elementary
end
end

/- ## HPeriod -/
section
/-
# Means of divisor sums with a periodic multiplier

A prefix has bounded discrepancy. Nonnegativity of the unmodulated weights
then gives the required bound on the complex mean.
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def periodMean (q : ℕ) (ξ : ℕ → ℂ) : ℂ := (∑ i ∈ range q, ξ i) / q
def sieveMean (q R : ℕ) (c : ℕ → ℝ) (ξ : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 R, (c d:ℂ) * (periodMean q (fun i => ξ (d*i)) / d)

variable {q R : ℕ} {ξ : ℕ → ℂ} {c : ℕ → ℝ} {N T : ℝ}

theorem Twist.range_norm (h : Twist q ξ) (m : ℕ) :
    ‖∑ i ∈ range m, ξ i‖ ≤ m := by
  simpa only [sum_const, nsmul_eq_mul, card_range, mul_one] using
    (norm_sum_le_of_le (range m) (fun i _ => h.bound i))

theorem Twist.mean_norm (h : Twist q ξ) (hq : 0 < q) : ‖periodMean q ξ‖ ≤ 1 := by
  rw [periodMean, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
  exact h.range_norm q

theorem Twist.period_range (h : Twist q ξ) (hq : 0 < q) (m : ℕ) :
    ‖(∑ i ∈ range m, ξ i) - m * periodMean q ξ‖ ≤ 2 * (q:ℝ) := by
  have hp : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have he : (q:ℂ)*periodMean q ξ = ∑ i ∈ range q, ξ i := by
    rw [periodMean,mul_div_cancel₀ _ hp]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < q
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, two_mul]
      have h₁ : (m:ℝ) ≤ q := Nat.cast_le.mpr hm.le
      exact add_le_add ((h.range_norm m).trans h₁)
        ((mul_le_of_le_one_right (by positivity) (h.mean_norm hq)).trans h₁)
    · have hmq : q ≤ m := le_of_not_gt hm
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmq
      have h₁ : (∑ i ∈ range k, ξ (q+i)) = ∑ i ∈ range k, ξ i :=
        sum_congr rfl (fun i _ => by rw [add_comm, h.modq])
      rw [sum_range_add, h₁, Nat.cast_add, add_mul, he, add_sub_add_left_eq_sub]
      exact ih k (by omega)

theorem Twist.period_ico (h : Twist q ξ) (hq : 0 < q) {a b : ℕ} (hab : a ≤ b) :
    ‖(∑ i ∈ Ico a b, ξ i) - ((b:ℂ) - a) * periodMean q ξ‖ ≤ 4 * (q:ℝ) := by
  rw [sum_Ico_eq_sub ξ hab, sub_mul, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans
    ((add_le_add (h.period_range hq b) (h.period_range hq a)).trans_eq (by ring))

theorem Twist.period_block (h : Twist q ξ) (hq : 0 < q) (hT : 0 ≤ T) :
    ‖(∑ i ∈ block 0 T, ξ i) - (T:ℂ) * periodMean q ξ‖ ≤ 5 * (q:ℝ) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₁ := h.period_ico hq (cut_mono hT)
  have he : ((cut T:ℂ) - cut 0) = ((⌊T⌋₊:ℝ):ℂ) := by simp [cut]
  rw [he] at h₁
  have h₂ : ‖(((⌊T⌋₊:ℝ):ℂ) - (T:ℂ)) * periodMean q ξ‖ ≤ 1 := by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ (abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one T],
      by linarith [Nat.floor_le hT]⟩) (norm_nonneg _) (h.mean_norm hq)
  have h₃ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_mul, sub_add_sub_cancel] at h₃
  exact h₃.trans (by linarith)

theorem sieve_discrepancy (hq : 0 < q) (hξ : Twist q ξ) (hT : 0 ≤ T)
    (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R) :
    ‖(∑ n ∈ block 0 T, (divisorSum R c n:ℂ) * ξ n) -
      (T:ℂ) * sieveMean q R c ξ‖ ≤ 5 * (q:ℝ) * R := by
  rw [divisor_expand le_rfl hT, sieveMean, mul_sum, ← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 5 * (q:ℝ)))
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro d hd
  let f i := ξ (d*i)
  have h := (hξ.scale d).period_block hq (div_nonneg hT (Nat.cast_nonneg (α := ℝ) d))
  rw [Complex.ofReal_div,Complex.ofReal_natCast] at h
  rw [zero_div, show (c d:ℂ)*(∑ m ∈ block 0 (T/d), ξ (d*m)) -
      (T:ℂ)*((c d:ℂ)*(periodMean q (fun i => ξ (d*i))/d)) =
      ((∑ m ∈ block 0 (T/d), f m) - T / (d:ℂ) * periodMean q f) * (c d:ℂ) by
        unfold f; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem sieve_discrepancy_nat (hq : 0 < q) (hξ : Twist q ξ)
    (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∑ n ∈ Ico a b, ((divisorSum R c n:ℂ) * ξ n - sieveMean q R c ξ)‖ ≤
      10 * (q:ℝ) * R := by
  have h₀ (t : ℕ) :
      ‖∑ n ∈ Ico 1 (t+1), ((divisorSum R c n:ℂ) * ξ n - sieveMean q R c ξ)‖ ≤
        5 * (q:ℝ) * R := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel]
    simpa only [block,cut,Nat.floor_zero,zero_add,Nat.floor_natCast,Complex.ofReal_natCast]
      using sieve_discrepancy hq hξ (Nat.cast_nonneg t) hm
  have h₁ := h₀ (a-1)
  have h₂ := h₀ (b-1)
  rw [Nat.sub_add_cancel ha] at h₁
  rw [Nat.sub_add_cancel (ha.trans hab), ← sum_Ico_consecutive _ ha hab] at h₂
  have h := (norm_sub_le _ _).trans (add_le_add h₂ h₁)
  rw [add_sub_cancel_left] at h
  exact h.trans_eq (by ring)

theorem sieveMean_one (R : ℕ) (c : ℕ → ℝ) :
    sieveMean 1 R c (fun _ => 1) = (average R c:ℂ) := by
  simp [sieveMean, periodMean, average, Complex.ofReal_sum, div_eq_mul_inv]

theorem sieveSum_nonneg_bound (hξ : Twist q ξ)
    (hc : ∀ n, 0 ≤ divisorSum R c n) (s : Finset ℕ) :
    ‖∑ n ∈ s, (divisorSum R c n:ℂ) * ξ n‖ ≤ ∑ n ∈ s, divisorSum R c n := by
  apply norm_sum_le_of_le
  intro n _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc n)]
  exact mul_le_of_le_one_right (hc n) (hξ.bound n)

theorem sieveMean_le (hq : 0 < q) (hξ : Twist q ξ)
    (hc : ∀ n, 0 ≤ divisorSum R c n) (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R) :
    ‖sieveMean q R c ξ‖ ≤ average R c := by
  by_contra! h
  let D := ‖sieveMean q R c ξ‖ - average R c
  have hd : 0 < D := sub_pos.mpr h
  let T := (5*(q:ℝ)*R + 5*(R:ℝ) + 1) / D
  have ht : 0 < T := by unfold T; positivity
  have he : T*D = 5*(q:ℝ)*R + 5*(R:ℝ) + 1 := div_mul_cancel₀ _ hd.ne'
  have h₁ := sieve_discrepancy hq hξ ht.le hm
  have h₂ := sieve_discrepancy (by decide : 0 < 1) (Twist.one 1) ht.le hm
  simp only [sieveMean_one,mul_one, Nat.cast_one,← Complex.ofReal_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h₂
  rw [norm_sub_rev] at h₁
  have h₃ := (norm_le_norm_sub_add _ _).trans
    (add_le_add h₁ (sieveSum_nonneg_bound hξ hc (block 0 T)))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.le] at h₃
  unfold D at he
  linarith only [he,h₃,(abs_le.mp h₂).2]

theorem average_nonneg (hc : ∀ n, 0 ≤ divisorSum R c n)
    (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R) : 0 ≤ average R c :=
  (norm_nonneg _).trans (sieveMean_le (by decide : 0 < 1) (Twist.one 1) hc hm)

end Erdos470.Elementary
end
end

/- ## HSignal -/
section
/-
# Harmonic phase variation and a discrete primitive

For low frequencies the phase difference is approximated to second order
in the logarithmic increment. The errors are bounded by a telescoping series.
-/
open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {a b n : ℕ} {u N T : ℝ}

theorem log_increment {x : ℝ} (hx : 0 < x) :
    (x+1)⁻¹ ≤ log (x+1) - log x ∧ log (x+1) - log x ≤ x⁻¹ := by
  have hp : 0 < x+1 := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hx hp)
  have hu := log_le_sub_one_of_pos (div_pos hp hx)
  rw [log_div hx.ne' hp.ne', show x / (x+1) = 1 - (x+1)⁻¹ by field_simp; ring] at hl
  rw [log_div hp.ne' hx.ne', add_div,div_self hx.ne',one_div] at hu
  exact ⟨by linarith, by linarith⟩

theorem log_increment_nat (hn : 0 < n) :
    ((n+1:ℕ):ℝ)⁻¹ ≤ log ((n+1:ℕ):ℝ) - log (n:ℝ) ∧
    log ((n+1:ℕ):ℝ) - log (n:ℝ) ≤ (n:ℝ)⁻¹ := by
  rw [Nat.cast_add, Nat.cast_one]
  exact log_increment (Nat.cast_pos.mpr hn)

theorem reciprocal_drop (hn : 0 < n) :
    (n:ℝ)⁻¹ * ((n+1:ℕ):ℝ)⁻¹ = (n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹ := by
  rw [Nat.cast_add, Nat.cast_one]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

theorem reciprocal_ico_bound (ha : 0 < a) (hab : a ≤ b) :
    (∑ n ∈ Ico a b, (n:ℝ)⁻¹) ≤ log (b:ℝ) - log (a:ℝ) + (a:ℝ)⁻¹ := by
  let f := fun n : ℕ => log (n:ℝ) - (n:ℝ)⁻¹
  have h (n : ℕ) (hn : n ∈ Ico a b) : (n:ℝ)⁻¹ ≤ f (n+1) - f n := by
    unfold f
    linarith [(log_increment_nat (ha.trans_le (mem_Ico.mp hn).1)).1]
  have hs := sum_le_sum h
  rw [sum_Ico_sub f hab] at hs
  unfold f at hs
  linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) b)]

theorem reciprocal_block_bound (hn : 0 < N) (ht : N ≤ T) :
    (∑ n ∈ block N T, (n:ℝ)⁻¹) ≤ log T - log N + 2/N := by
  have ha := hn.trans (lt_cut N)
  have hu := hn.trans_le ht
  have h₁ := log_le_log hn (lt_cut N).le
  have h₂ := log_le_log (hu.trans (lt_cut T)) (cut_le hu.le)
  have h₃ := (inv_le_inv₀ ha hn).mpr (lt_cut N).le
  have h₄ := (inv_le_inv₀ hu hn).mpr ht
  refine (reciprocal_ico_bound (Nat.cast_pos.mp ha) (cut_mono ht)).trans ?_
  rw [div_eq_mul_inv]
  linarith [(log_increment hu).2]

theorem phase_lip (x y : ℝ) : ‖phase x - phase y‖ ≤ 8 * |x-y| := by
  rw [show phase x - phase y = (phase (x-y) - 1) * phase y by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel],norm_mul,norm_phase,mul_one]
  exact (norm_phase_sub_one_le _).trans
    (mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (abs_nonneg _))

theorem signal_variation (u : ℝ) (hn : 0 < n) :
    ‖signal u n - signal u (n+1)‖ ≤
      (1+8*|u|) * (n:ℝ)⁻¹ - (1+8*|u|) * ((n+1:ℕ):ℝ)⁻¹ := by
  let x := u*log (n:ℝ)
  let y := u*log ((n+1:ℕ):ℝ)
  have hd := log_increment_nat hn
  have h₀ : 0 ≤ log ((n+1:ℕ):ℝ) - log (n:ℝ) := (by positivity : 0 ≤ ((n+1:ℕ):ℝ)⁻¹).trans hd.1
  have hp : ‖phase x - phase y‖ ≤ 8 * (|u| * (n:ℝ)⁻¹) := by
    refine (phase_lip x y).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [abs_sub_comm]
    unfold x y
    rw [← mul_sub, abs_mul, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left hd.2 (abs_nonneg _)
  rw [show signal u n - signal u (n+1) =
      phase x * ((n:ℂ)⁻¹ - ((n+1:ℕ):ℂ)⁻¹) + (phase x - phase y) * ((n+1:ℕ):ℂ)⁻¹ by
    unfold signal x y
    ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_phase, one_mul, reciprocal_step hn, norm_mul, norm_inv,Complex.norm_natCast]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (by positivity))).trans_eq ?_
  linear_combination 8*|u| * reciprocal_drop hn

theorem signal_abel (u : ℝ) (z : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hn : 0 < N) (ht : N ≤ T)
    (hz : ∀ j ∈ Icc (cut N) (cut T), ‖∑ i ∈ Ico (cut N) j, z i‖ ≤ A) :
    ‖∑ n ∈ block N T, z n * signal u n‖ ≤ A * (1+8*|u|) / N := by
  have hu := hn.trans (lt_cut N)
  have ha : 0 < cut N := Nat.cast_pos.mp hu
  refine (abel_bound z (signal u) (fun n => (1+8*|u|)*(n:ℝ)⁻¹)
    (cut_mono ht) hA hz ?_ ?_).trans ?_
  · rw [norm_signal]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · exact fun n h => signal_variation u (ha.trans_le (mem_Ico.mp h).1)
  · rw [← mul_assoc, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hn (lt_cut N).le

theorem sieve_abel {q R : ℕ} {ξ : ℕ → ℂ} {c : ℕ → ℝ} (hq : 0 < q) (hξ : Twist q ξ)
    (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R) (hn : 0 < N) (ht : N ≤ T) (u : ℝ) :
    ‖sieveSum N T R c ξ u - sieveMean q R c ξ * ∑ n ∈ block N T, signal u n‖ ≤
      10*(q:ℝ)*R * (1+8*|u|)/N := by
  have ha : 1 ≤ cut N := Nat.cast_pos.mp (hn.trans (lt_cut N))
  have h := signal_abel u (fun n => (divisorSum R c n:ℂ) * ξ n - sieveMean q R c ξ)
    (show 0 ≤ 10*(q:ℝ)*R by positivity) hn ht (fun j hj =>
      sieve_discrepancy_nat hq hξ hm ha (mem_Icc.mp hj).1)
  rw [sieveSum,mul_sum,← sum_sub_distrib]
  simpa only [sub_mul,mul_assoc] using h

private theorem exp_defect {A : ℂ} {d r s : ℝ}
    (hd : 0 ≤ d) (hr : d ≤ r) (hs : s ≤ d) (h₁ : ‖A‖ * r ≤ 1)
    (h₂ : r^2 ≤ 2*(r-s)) :
    ‖A * (r:ℂ) - (Complex.exp (A*(d:ℂ)) - 1)‖ ≤ 3*(1+‖A‖)^2*(r-s) := by
  have hp := hd.trans hr
  have hh : ‖A*(d:ℂ)‖ ≤ ‖A‖ * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  have he := (Complex.norm_exp_sub_one_sub_id_le (hh.trans h₁)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hh 2)
  rw [mul_pow] at he
  have h₃ := he.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  have hu : ‖A * (r:ℂ) - A * (d:ℂ)‖ ≤ ‖A‖*(r-s) := by
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hs) (norm_nonneg _)
  have h := (norm_sub_le _ _).trans (add_le_add hu h₃)
  rw [sub_sub_sub_cancel_right] at h
  refine h.trans ?_
  rw [← mul_assoc (‖A‖^2), ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg A]) (sub_nonneg.mpr (hs.trans hr))

private def logFreq (u : ℝ) : ℂ := 2*(π:ℂ)*Complex.I*(u:ℂ)

private theorem logFreq_bound (u : ℝ) : |u| ≤ ‖logFreq u‖ ∧ ‖logFreq u‖ ≤ 8*|u| := by
  simp only [logFreq, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, abs_of_pos pi_pos]
  constructor
  · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [two_le_pi])
  · exact mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (abs_nonneg _)

private theorem log_phase_exp (u x : ℝ) :
    phase (u*x) = Complex.exp (logFreq u * (x:ℂ)) := by
  simp only [phase, Complex.ofReal_mul, logFreq, mul_assoc]

private theorem phase_defect (hn : 0 < n) (hu : ‖logFreq u‖ ≤ (n:ℝ)) :
    ‖logFreq u * signal u n -
      (phase (u * log ((n+1:ℕ):ℝ)) - phase (u * log (n:ℝ)))‖ ≤
      3*(1+‖logFreq u‖)^2 * ((n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  let d := log ((n+1:ℕ):ℝ) - log (n:ℝ)
  have he : phase (u * log ((n+1:ℕ):ℝ)) =
      Complex.exp (logFreq u * (d:ℂ)) * phase (u * log (n:ℝ)) := by
    rw [← log_phase_exp, ← phase_add, ← mul_add, sub_add_cancel]
  obtain ⟨hl,hr⟩ := log_increment_nat hn
  have hh := exp_defect (A := logFreq u) (d := d) (by
    exact (show 0 ≤ ((n+1:ℕ):ℝ)⁻¹ by positivity).trans hl) hr hl
    (by rw [← div_eq_mul_inv, div_le_iff₀ hp, one_mul]; exact hu)
    (by
      rw [← reciprocal_drop hn,Nat.cast_add,Nat.cast_one]
      field_simp
      linarith)
  rw [he,signal,show logFreq u * (phase (u*log (n:ℝ)) / n) -
      (Complex.exp (logFreq u * (d:ℂ)) * phase (u * log (n:ℝ)) - phase (u*log (n:ℝ))) =
      (logFreq u * (((n:ℝ)⁻¹):ℂ) - (Complex.exp (logFreq u*(d:ℂ)) - 1)) *
        phase (u*log (n:ℝ)) by push_cast; ring,
    norm_mul,norm_phase,mul_one]
  simpa only [Complex.ofReal_inv] using hh

theorem signal_modulated (hn : 1 ≤ N) (ht : N ≤ T) (hu : (1+8*|u|)^2 ≤ N) :
    |u| * ‖∑ n ∈ block N T, signal u n‖ ≤ 5 := by
  let a := cut N
  let b := cut T
  let L := logFreq u
  let F (n : ℕ) := phase (u*log (n:ℝ))
  have ha : 0 < (a:ℝ) := by unfold a; linarith [lt_cut N]
  have hab : a ≤ b := cut_mono ht
  have hL : (1+‖L‖)^2 ≤ (a:ℝ) :=
    (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (logFreq_bound u).2) 2).trans (hu.trans (lt_cut N).le)
  have h₁ : ‖L‖ ≤ (a:ℝ) := by nlinarith [norm_nonneg L]
  have hd : ‖∑ n ∈ Ico a b, (L * signal u n - (F (n+1) - F n))‖ ≤
      ∑ n ∈ Ico a b, 3*(1+‖L‖)^2 * ((n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹) := by
    apply norm_sum_le_of_le
    intro n h
    exact phase_defect ((Nat.cast_pos.mp ha).trans_le (mem_Ico.mp h).1)
      (h₁.trans (Nat.cast_le.mpr (mem_Ico.mp h).1))
  have hs := sum_Ico_sub (fun i => -(i:ℝ)⁻¹) hab
  simp only [neg_sub_neg] at hs
  rw [sum_sub_distrib, ← mul_sum, sum_Ico_sub F hab, ← mul_sum, hs] at hd
  have h₃ : ‖L * ∑ n ∈ Ico a b, signal u n‖ ≤ 5 := by
    have h₄ : 3*(1+‖L‖)^2 * ((a:ℝ)⁻¹ - (b:ℝ)⁻¹) ≤ 3 := by
      refine (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ ha]
      linarith
    have h₅ := norm_sub_le (F b) (F a)
    simp only [F,norm_phase] at h₅
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add (hd.trans h₄) h₅).trans_eq (by norm_num))
  rw [norm_mul] at h₃
  exact (mul_le_mul_of_nonneg_right (logFreq_bound u).1 (norm_nonneg _)).trans h₃

theorem signal_trivial (hn : 0 < N) (ht : N ≤ T) (u : ℝ) :
    ‖∑ n ∈ block N T, signal u n‖ ≤ log T - log N + 2/N := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_signal] using (show (∑ n ∈ block N T, ‖signal u n‖) ≤ log T - log N + 2/N by
    simpa only [norm_signal] using reciprocal_block_bound hn ht)

end Erdos470.Elementary
end
end

/- ## HSieve -/
section
/-
# Uniform estimates for the Brun upper polynomial

The large frequencies use the additive twist estimate. For the smaller ones
we use bounded discrepancy and the discrete primitive of the phase.
-/
open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {q R X : ℕ} {ξ : ℕ → ℂ} {c : ℕ → ℝ} {N T u a b B : ℝ}

theorem sieve_low (hq : 0 < q) (hξ : Twist q ξ)
    (hc : ∀ n, 0 ≤ divisorSum R c n) (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R)
    (hn : 0 < N) (ht : N ≤ T) (u : ℝ) :
    ‖sieveSum N T R c ξ u‖ ≤ average R c * ‖∑ n ∈ block N T, signal u n‖ +
      10*(q:ℝ)*R * (1+8*|u|)/N := by
  have h := sieve_abel hq hξ hm hn ht u
  rw [add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add h ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (sieveMean_le hq hξ hc hm) (norm_nonneg _)

theorem sieve_mass (hc : ∀ n, 0 ≤ divisorSum R c n) (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R)
    (hn : 0 < N) (ht : N ≤ T) :
    (∑ n ∈ block N T, divisorSum R c n / n) ≤
      average R c * (log T - log N + 2/N) + 10*(R:ℝ)/N := by
  have h := sieve_low (by decide : 0 < 1) (Twist.one 1) hc hm hn ht 0
  have he : sieveSum N T R c (fun _ => 1) 0 =
      ((∑ n ∈ block N T, divisorSum R c n / n:ℝ):ℂ) := by
    simp only [sieveSum,signal,zero_mul, phase_zero,one_mul,
      Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_natCast]
    simp only [div_eq_mul_inv, one_mul]
  rw [he, Complex.norm_real, Real.norm_eq_abs,Nat.cast_one,mul_one,abs_zero,mul_zero,
    add_zero,mul_one] at h
  exact (le_abs_self _).trans (h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (signal_trivial hn ht 0) (average_nonneg hc hm)) le_rfl))

private theorem signal_low_bound (hW : 1 ≤ log (X:ℝ)) (hp : 0 < (X:ℝ)) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hn : 1 ≤ N) (ht : N ≤ T) (ht' : T ≤ (X:ℝ)^b)
    (hu : (1+8*|u|)^2 ≤ N) :
    B / log (X:ℝ) * ‖∑ n ∈ block N T, signal u n‖ ≤
      B*(b+7) / (1+log (X:ℝ)*|u|) := by
  have hw : 0 < log (X:ℝ) := by linarith
  have hs := signal_trivial (by linarith : 0 < N) ht u
  have h₁ : log T ≤ b*log (X:ℝ) := (log_le_log (by linarith) ht').trans_eq (log_rpow hp _)
  have h₂ := log_nonneg hn
  have h₃ : 2/N ≤ 2 := (div_le_iff₀ (by linarith : 0 < N)).mpr (by linarith)
  have h₄ := signal_modulated hn ht hu
  have h₅ : ‖∑ n ∈ block N T, signal u n‖ * (1 + log (X:ℝ)*|u|) ≤
      (b+7)*log (X:ℝ) := by
    linarith only [h₁,h₂,h₃,hW,hs,mul_le_mul_of_nonneg_left h₄ hw.le]
  rw [le_div_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ B/log (X:ℝ))).trans_eq
    (by field_simp)

theorem sieve_mass_eventually (ha : 0 < a) (hB : 0 ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∀ N T : ℝ, (X:ℝ)^a ≤ N → N ≤ T →
      ∀ R : ℕ, (R:ℝ) ≤ (X:ℝ)^(a/3) → ∀ c : ℕ → ℝ, (∀ n, 0 ≤ divisorSum R c n) →
      (∑ d ∈ Icc 1 R, |c d|) ≤ R → average R c ≤ B / log (X:ℝ) →
        (∑ n ∈ block N T, divisorSum R c n / n) ≤
          B * ((log T - log N) / log (X:ℝ)) + (X:ℝ)^(-(a/3)) := by
  have ha' : 0 < a/3 := by positivity
  filter_upwards [pow_eventually (2*B+10) ha',prod_nat_log_atTop.eventually
    (eventually_ge_atTop 1),eventually_ge_atTop 1] with X h₀ hW hX
  intro N T hN hT R hR c hc hm hu
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hp : 0 < (X:ℝ) := by linarith
  have hw : 0 < log (X:ℝ) := by linarith
  have hn := (one_le_rpow hx ha.le).trans hN
  have hn' : 0 < N := by linarith
  have ht := log_le_log hn' hT
  have h₁ := one_le_rpow hx ha'.le
  have h₂ : 2 * average R c + 10*R ≤ ((X:ℝ)^(a/3))^2 := by
    have hs := hu.trans (div_le_self hB hW)
    rw [sq]
    nlinarith only [hs,hR,mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (X:ℝ)^(a/3)),
      le_mul_of_one_le_right hB h₁]
  have h₃ : (2 * average R c + 10*R)/N ≤ (X:ℝ)^(-(a/3)) := by
    refine ((div_le_div_of_nonneg_right h₂ hn'.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hN)).trans_eq ?_
    rw [← rpow_mul_natCast hp.le,← rpow_sub hp]
    congr 1
    push_cast
    ring
  refine (sieve_mass hc hm hn' hT).trans ?_
  exact le_trans (le_of_eq (by ring)) (add_le_add
    (show average R c * (log T - log N) ≤ B * ((log T - log N) / log (X:ℝ)) from
      (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht)).trans_eq (by ring)) h₃)

/-- A uniform kernel estimate for low and high frequencies. -/
theorem sieve_kernel (ha : 0 < a) (hb : 0 ≤ b) (hB : 0 ≤ B) (C : ℝ) (hq : 0 < q) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop,
      ∀ N T : ℝ, (X:ℝ)^a ≤ N → N ≤ T → T ≤ (X:ℝ)^b →
      ∀ R : ℕ, (R:ℝ) ≤ (X:ℝ)^(a/3) → ∀ c : ℕ → ℝ, (∀ d, |c d| ≤ 1) →
      (∀ n, 0 ≤ divisorSum R c n) → (∑ d ∈ Icc 1 R, |c d|) ≤ R →
      average R c ≤ B / log (X:ℝ) →
      ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, |u| ≤ (X:ℝ)^C →
        ‖sieveSum N T R c ξ u‖ ≤ B*(b+7) / (1+log (X:ℝ)*|u|) + (X:ℝ)^(-κ) := by
  obtain ⟨κ,hκ,hhi⟩ := sieve_high ha b C hq
  refine ⟨min κ (a/6), lt_min hκ (by positivity),?_⟩
  filter_upwards [hhi,pow_eventually 81 (by positivity : 0 < a/3),
    pow_eventually (90*(q:ℝ)) (by positivity : 0 < a/6),
    prod_nat_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with X hhi h₁ h₂ hW hX
  intro N T hN hT hT' R hR c hc hc' hm hu ξ hξ u huv
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hp : 0 < (X:ℝ) := by linarith
  have hw : 0 < log (X:ℝ) := by linarith
  have hn := (one_le_rpow hx ha.le).trans hN
  have hn' : 0 < N := by linarith
  rcases le_total ((X:ℝ)^(a/3)) |u| with hlarge | hsmall
  · exact (hhi _ _ hN hT hT' R hR c hc ξ hξ u hlarge huv).trans
      ((rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_left _ _))).trans
        (le_add_of_nonneg_left (by positivity)))
  have hu' : 1+8*|u| ≤ 9*(X:ℝ)^(a/3) := by linarith
  have h₃ : (1+8*|u|)^2 ≤ N := by
    calc
      _ ≤ (9*(X:ℝ)^(a/3))^2 := pow_le_pow_left₀ (by positivity) hu' _
      _ = 81 * ((X:ℝ)^(a/3))^2 := by ring
      _ ≤ (X:ℝ)^(a/3) * ((X:ℝ)^(a/3))^2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
      _ = (X:ℝ)^a := by
        rw [← rpow_mul_natCast hp.le, ← rpow_add hp]
        congr 1
        push_cast
        ring
      _ ≤ N := hN
  refine (sieve_low hq hξ hc' hm hn' hT u).trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans
      (signal_low_bound hW hp hb hB hn hT hT' h₃)
  · rw [div_le_iff₀ hn']
    calc
      _ ≤ 10*(q:ℝ)*(X:ℝ)^(a/3) * (9*(X:ℝ)^(a/3)) := by gcongr
      _ = 90*(q:ℝ)*((X:ℝ)^(a/3))^2 := by ring
      _ ≤ (X:ℝ)^(a/6)*((X:ℝ)^(a/3))^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
      _ = (X:ℝ)^(-(a/6)) * (X:ℝ)^a := by
        rw [← rpow_mul_natCast hp.le,← rpow_add hp,← rpow_add hp]
        congr 1
        push_cast
        ring
      _ ≤ _ := mul_le_mul
        (rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_right _ _))) hN
        (by positivity) (by positivity)

theorem neg_power_eventually {κ ε : ℝ} (hκ : 0 < κ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^(-κ) ≤ ε :=
  ((tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually_le_const he

/-- Uniform form of (9) on arbitrary truncated intervals. -/
theorem sieve_cancel (ha : 0 < a) (hb : 0 ≤ b) (hB : 0 ≤ B) (C : ℝ) (hq : 0 < q)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N T : ℝ, (X:ℝ)^a ≤ N → N ≤ T → T ≤ (X:ℝ)^b →
      ∀ R : ℕ, (R:ℝ) ≤ (X:ℝ)^(a/3) → ∀ c : ℕ → ℝ, (∀ d, |c d| ≤ 1) →
      (∀ n, 0 ≤ divisorSum R c n) → (∑ d ∈ Icc 1 R, |c d|) ≤ R →
      average R c ≤ B / log (X:ℝ) →
      ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
        ‖sieveSum N T R c ξ u‖ ≤ ε := by
  obtain ⟨κ,hκ,h⟩ := sieve_kernel ha hb hB C hq
  filter_upwards [h,neg_power_eventually hκ (half_pos he),
    prod_nat_log_atTop.eventually (eventually_ge_atTop (B*(b+7)/(ε/2)/t)),
    prod_nat_log_atTop.eventually (eventually_ge_atTop 0)] with X h h₁ h₂ hW
  intro N T hN hT hT' R hR c hc hc' hm hu ξ hξ u hut huv
  refine (h _ _ hN hT hT' R hR c hc hc' hm hu ξ hξ u huv).trans ?_
  have h₃ : B*(b+7)/(ε/2) ≤ log (X:ℝ) * |u| :=
    ((div_le_iff₀ ht).mp h₂).trans (mul_le_mul_of_nonneg_left hut hW)
  have h₄ : B*(b+7) / (1+log (X:ℝ)*|u|) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity), mul_comm (ε/2), ← div_le_iff₀ (half_pos he)]
    exact h₃.trans (le_add_of_nonneg_left zero_le_one)
  exact (add_le_add h₄ h₁).trans_eq (add_halves ε)

end Erdos470.Elementary
end
end

/- ## HUpper -/
section
/-
# Brun weights at fixed logarithmic scales
-/
open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

structure HarmonicUpper (X z : ℕ) (a B : ℝ) (R : ℕ) (c : ℕ → ℝ) : Prop where
  level : (R:ℝ) ≤ (X:ℝ)^(a/3)
  upper : ∀ n, rho z n ≤ divisorSum R c n
  mass : (∑ d ∈ Icc 1 R, |c d|) ≤ R
  bound : ∀ d, |c d| ≤ 1
  mean : average R c ≤ B / log (X:ℝ)

structure HarmonicError (X z : ℕ) (B : ℝ) (R : ℕ) (c v : ℕ → ℝ) : Prop where
  error : ∀ n, divisorSum R c n - rho z n ≤ divisorSum R v n
  mass : (∑ d ∈ Icc 1 R, |v d|) ≤ R
  mean : average R v ≤ B / log (X:ℝ)

variable {X z R q : ℕ} {a b δ B D : ℝ} {c v : ℕ → ℝ} {ξ : ℕ → ℂ}

theorem HarmonicUpper.nonneg (h : HarmonicUpper X z a B R c) (n : ℕ) :
    0 ≤ divisorSum R c n := (rho_nonneg z n).trans (h.upper n)

theorem HarmonicError.nonneg (h : HarmonicError X z D R c v) (h' : HarmonicUpper X z a B R c)
    (n : ℕ) : 0 ≤ divisorSum R v n :=
  (sub_nonneg.mpr (h'.upper n)).trans (h.error n)

theorem HarmonicUpper.enlarge (h : HarmonicUpper X z a B R c) {y : ℕ} (hy : z ≤ y) :
    HarmonicUpper X y a B R c :=
  ⟨h.level, fun n => (rho_mono hy n).trans (h.upper n), h.mass,h.bound,h.mean⟩

theorem harmonic_weights : ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ δ a : ℝ, 0 < δ → δ * (20*L : ℕ) ≤ a/3 →
    ∀ᶠ X : ℕ in atTop, ∃ R c v,
      HarmonicUpper X ⌊(X:ℝ)^δ⌋₊ a (8/δ) R c ∧
      HarmonicError X ⌊(X:ℝ)^δ⌋₊ (4*exp (-(L:ℝ))/δ) R c v := by
  obtain ⟨L₀,h₀,h⟩ := bounded_weights 1 le_rfl
  refine ⟨L₀,h₀,?_⟩
  intro L hL δ a hd ha
  filter_upwards [pow_eventually 2 hd, eventually_ge_atTop 2] with X hX hx
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have hw := log_pos hx'
  let z := ⌊(X:ℝ)^δ⌋₊
  let R := ⌊(X:ℝ)^(a/3)⌋₊
  have hz : 2 ≤ z := Nat.le_floor (by simpa using hX)
  have hr : z^(20*L) ≤ R := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^δ))
      _).trans ?_
    rw [← rpow_mul_natCast hp.le]
    exact rpow_le_rpow_of_exponent_le hx'.le ha
  obtain ⟨c,v,hw',hc⟩ := h hz hL hr
  have hlog : δ * log (X:ℝ) ≤ log ((z:ℝ)+1) := by
    rw [← log_rpow hp]
    exact log_le_log (by positivity) (Nat.lt_floor_add_one _).le
  refine ⟨R,c,v,⟨Nat.floor_le (by positivity),hw'.upper,hw'.mass,hc,?_⟩,
    ⟨hw'.error,hw'.err_mass,?_⟩⟩
  · rw [div_div]
    exact hw'.mean.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog)
  · have he := hw'.err_mean
    rw [neg_one_mul] at he
    rw [div_div]
    exact he.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog)

theorem harmonic_upper : ∃ K : ℝ, 1 ≤ K ∧ ∀ a δ : ℝ, 0 < a → a ≤ δ →
    ∀ᶠ X : ℕ in atTop, ∃ R c, HarmonicUpper X ⌊(X:ℝ)^δ⌋₊ a (K/a) R c := by
  obtain ⟨L,hL,h⟩ := harmonic_weights
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl' : 0 < (L:ℝ) := by linarith
  refine ⟨480 * L,by linarith,?_⟩
  intro a δ ha hd
  let e := a/(60*L)
  have he : 0 < e := by unfold e; positivity
  have hed : e ≤ δ := by
    exact (div_le_self ha.le (by linarith : 1 ≤ 60*(L:ℝ))).trans hd
  have h₁ : e * (20*L:ℕ) ≤ a/3 := by
    unfold e
    push_cast
    exact le_of_eq (by field_simp; ring)
  filter_upwards [h L le_rfl e a he h₁, eventually_ge_atTop 1] with X hX hx
  obtain ⟨R,c,v,hc,_⟩ := hX
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  rw [show 480 * (L:ℝ) / a = 8 / e by unfold e; field_simp; ring]
  exact ⟨R,c,hc.enlarge (Nat.floor_mono (rpow_le_rpow_of_exponent_le hx' hed))⟩

theorem harmonic_upper_mass (ha : 0 < a) (hab : a ≤ b) (hB : 0 ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∀ z R : ℕ, ∀ c,
      HarmonicUpper X z a B R c →
      (∑ n ∈ band X a b, divisorSum R c n / n) ≤ B * (b-a) + (X:ℝ)^(-(a/3)) := by
  filter_upwards [sieve_mass_eventually ha hB, eventually_ge_atTop 2] with X h hx
  intro z R c hc
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have h₁ := h _ _ le_rfl (rpow_le_rpow_of_exponent_le hx'.le hab)
    R hc.level c hc.nonneg hc.mass hc.mean
  rw [band_eq_block]
  exact h₁.trans_eq (by rw [log_rpow hp, log_rpow hp, ← sub_mul,
    mul_div_cancel_right₀ _ (log_pos hx').ne'])

end Erdos470.Elementary
end
end

/- ## HLarge -/
section
/-
# Cubic moments on the large values

Apply the weighted Gram inequality to the upper polynomial. On a subset of
the grid only its cardinality enters the row bound. This keeps powers of
the ambient logarithm out of the final cubic moment.
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {δ a b D H E θ : ℝ} {X : ℕ} {w : ℕ → ℝ} {ξ : ℕ → ℂ}
variable {S : Finset ℤ}

def HasRoughCancellation (δ a b : ℝ) (ξ : ℕ → ℂ) : Prop :=
  ∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ u : ℝ,
    t ≤ |u| → |u| ≤ (X:ℝ)^2 → ‖harmonic X ⌊(X:ℝ)^δ⌋₊ a b ξ u‖ ≤ ε

end Erdos470.Elementary
end
end

/- ## ProdCancel -/
section
/-
# From rough cancellation to both small-factor estimates
-/

namespace Erdos470.Elementary.Transfer

/-- The qualitative cancellation hypothesis from (12), restricted to
the fixed periods and endpoints used in the proof. -/
def PeriodicRoughCancellation : Prop :=
  ∀ {q : ℕ} {δ a b : ℝ} {ξ : ℕ → ℂ}, 0 < q → 0 < δ → δ ≤ a → a < b → b ≤ 0.4 →
    Twist q ξ → HasRoughCancellation δ a b ξ

end Erdos470.Elementary.Transfer
end

/- ## HMertens -/
section
/-
# Mertens on moving logarithmic intervals
-/
open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace Erdos470.Elementary

variable {X : ℕ} {a b t : ℝ}

theorem band_prefix (X : ℕ) (a b : ℝ) {M : Type} [AddCommMonoid M] (f : ℕ → M)
    (hx : 1 ≤ (X:ℝ)) (hab : a ≤ b) :
    (∑ n ∈ Icc 1 ⌊(X:ℝ)^a⌋₊, f n) + ∑ n ∈ band X a b, f n =
      ∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, f n := by
  have h₁ (n : ℕ) : Icc 1 n = Ico 1 (n+1) := by ext i; simp
  rw [h₁,h₁,band_eq_block,block,cut,cut]
  exact sum_Ico_consecutive f (by omega) (cut_mono (rpow_le_rpow_of_exponent_le hx hab))

theorem band_split {M : Type} [AddCommMonoid M] (f : ℕ → M)
    (hx : 1 ≤ (X:ℝ)) (hat : a ≤ t) (htb : t ≤ b) :
    (∑ n ∈ band X a t, f n) + ∑ n ∈ band X t b, f n =
      ∑ n ∈ band X a b, f n := by
  rw [band_eq_block,band_eq_block,band_eq_block]
  exact sum_Ico_consecutive f (cut_mono (rpow_le_rpow_of_exponent_le hx hat))
    (cut_mono (rpow_le_rpow_of_exponent_le hx htb))

theorem mem_log_band (hx : 1 < (X:ℝ)) {n : ℕ} (hn : n ∈ band X a b) :
    0 < n ∧ a < log (n:ℝ) / log (X:ℝ) ∧ log (n:ℝ)/log (X:ℝ) ≤ b := by
  have hp : 0 < (X:ℝ) := by linarith
  have hw := log_pos hx
  rw [band_eq_block, mem_block (by positivity) (by positivity)] at hn
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn.1
  have h₁ := log_lt_log (by positivity) hn.1
  have h₂ := log_le_log hn' hn.2
  rw [log_rpow hp] at h₁ h₂
  exact ⟨Nat.cast_pos.mp hn', (lt_div_iff₀ hw).mpr h₁, (div_le_iff₀ hw).mpr h₂⟩

theorem mem_log_band_iff (hx : 1 < (X:ℝ)) {n : ℕ} (hn : 0 < n) :
    n ∈ band X a b ↔ a < log (n:ℝ)/log (X:ℝ) ∧ log (n:ℝ)/log (X:ℝ) ≤ b := by
  have hp : 0 < (X:ℝ) := by linarith
  have hw := log_pos hx
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [band_eq_block, mem_block (by positivity) (by positivity),lt_div_iff₀ hw,div_le_iff₀ hw,
    ← log_rpow hp a,← log_rpow hp b,log_lt_log_iff (by positivity) hn',
    log_le_log_iff hn' (by positivity)]

theorem mertens_transfer {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → |(∑ i ∈ Icc 1 n, f i / i) - log (n:ℝ)| ≤ C)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |(∑ n ∈ band X a b, f n / log (X:ℝ) / n) - (b-a)| ≤ ε := by
  filter_upwards [prod_nat_log_atTop.eventually (eventually_ge_atTop ((2*C+2)/ε)),
    eventually_ge_atTop 2] with X h hx
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have hw := log_pos hx'
  have h₀ (t : ℝ) (ht : 0 ≤ t) :
      |(∑ n ∈ Icc 1 ⌊(X:ℝ)^t⌋₊, f n / n) - t*log (X:ℝ)| ≤ C+1 := by
    let m := ⌊(X:ℝ)^t⌋₊
    have hh : 1 ≤ m := Nat.le_floor (by simpa using one_le_rpow hx'.le ht)
    have hm : (1:ℝ) ≤ m := by exact_mod_cast hh
    have hm' : 0 < (m:ℝ) := by linarith
    have h₁ := log_le_log hm' (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^t))
    have h₂ := log_le_log (by positivity) (Nat.lt_floor_add_one ((X:ℝ)^t)).le
    rw [log_rpow hp] at h₁ h₂
    have h₃ := (log_increment hm').2.trans (inv_le_one_of_one_le₀ hm)
    rw [abs_le]
    obtain ⟨h₄,h₅⟩ := abs_le.mp (hf m hh)
    exact ⟨by linarith,by linarith⟩
  intro a b ha hab
  obtain ⟨hl,hu⟩ := abs_le.mp (h₀ a ha)
  obtain ⟨hl',hu'⟩ := abs_le.mp (h₀ b (ha.trans hab))
  have hs := band_prefix X a b (fun n => f n / n) hx'.le hab
  have hr := (div_le_iff₀ he).mp h
  simp_rw [div_right_comm (f _) (log (X:ℝ)), ← sum_div]
  rw [abs_le, le_sub_iff_add_le, le_div_iff₀ hw, sub_le_iff_le_add, div_le_iff₀ hw]
  constructor <;> linarith

theorem mertens_band {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |(∑ p ∈ band X a b with p.Prime, log (p:ℝ) / log (X:ℝ) / p) - (b-a)| ≤ ε := by
  obtain ⟨C,_,h⟩ := mertens
  let f (n : ℕ) := if n.Prime then log (n:ℝ) else 0
  have hf (n : ℕ) (hn : 1 ≤ n) : |(∑ i ∈ Icc 1 n, f i / i) - log (n:ℝ)| ≤ C := by
    simpa only [f, sum_filter,ite_div,zero_div] using h n hn
  simpa only [f, sum_filter,ite_div,zero_div] using mertens_transfer hf he

end Erdos470.Elementary
end
end

/- ## HMangoldt -/
section
/-
# Mertens with prime powers

A factorial identity bounds the discrepancy by the first Chebyshev sum
over prime powers divided by the endpoint. The difference between the two
versions of Mertens then handles higher powers without a separate estimate.
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace Erdos470.Elementary

theorem lambda_nonnegative (n : ℕ) : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg

theorem prefix_dvd {n m : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) :
    m.divisors = (Icc 1 n).filter (fun d => d ∣ m) := by
  ext d
  rw [Nat.mem_divisors,mem_filter,mem_Icc]
  constructor
  · intro h
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm,(Nat.le_of_dvd hm h.1).trans hn⟩,h.1⟩
  · exact fun h => ⟨h.2,by omega⟩

theorem lambda_factorial (n : ℕ) :
    log (n.factorial:ℝ) = ∑ d ∈ Icc 1 n, Λ d * ((n/d:ℕ):ℝ) := by
  have h₁ : (∑ i ∈ Icc 1 n, log (i:ℝ)) = log (n.factorial:ℝ) := by
    rw [show Icc 1 n = Ico 1 (n+1) by ext i; simp, ← prod_Ico_id_eq_factorial n,
      Nat.cast_prod, log_prod]
    intro i hi
    exact Nat.cast_ne_zero.mpr (show 0 < i from (mem_Ico.mp hi).1).ne'
  rw [← h₁]
  have h₂ (m : ℕ) (hm : m ∈ Icc 1 n) :
      log (m:ℝ) = ∑ d ∈ Icc 1 n, if d ∣ m then Λ d else 0 := by
    rw [← ArithmeticFunction.vonMangoldt_sum, prefix_dvd (mem_Icc.mp hm).1 (mem_Icc.mp hm).2,
      sum_filter]
  rw [sum_congr rfl h₂,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const,nsmul_eq_mul,show Icc 1 n = Ioc 0 n by
    ext i; rw [mem_Icc,mem_Ioc]; omega,Nat.Ioc_filter_dvd_card_eq_div,mul_comm]

theorem lambda_mertens (n : ℕ) (hn : 1 ≤ n) :
    |(∑ i ∈ Icc 1 n, Λ i / i) - log (n:ℝ)| ≤ 7 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : log (n.factorial:ℝ) ≤ (∑ d ∈ Icc 1 n, Λ d/d) * n := by
    rw [lambda_factorial,sum_mul]
    apply sum_le_sum
    intro d hd
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le (lambda_nonnegative _)
  have h₂ : (∑ d ∈ Icc 1 n, Λ d/d) * n ≤ log (n.factorial:ℝ) + Chebyshev.psi n := by
    rw [lambda_factorial,Chebyshev.psi,Nat.floor_natCast,show Ioc 0 n = Icc 1 n by
      ext i; rw [mem_Icc,mem_Ioc]; omega,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hd₁ := (mem_Icc.mp hd).1
    have hd₂ : 0 < (d:ℝ) := by exact_mod_cast hd₁
    have hu : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ hd₂,mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ n hd₁).le
    rw [div_mul_eq_mul_div,mul_div_assoc,← mul_add_one]
    exact mul_le_mul_of_nonneg_left hu (lambda_nonnegative _)
  have h₃ : Chebyshev.psi n ≤ 7 * (n:ℝ) := by
    refine (Chebyshev.psi_le_const_mul_self hp.le).trans ?_
    exact mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) hp.le
  obtain ⟨hl,hu⟩ := log_factorial_bounds hn
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [h₁,hl,hp]
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [h₂,h₃,hu]

def logIndex (X n : ℕ) := log (n:ℝ)/log (X:ℝ)
def vm (X n : ℕ) : ℝ := Λ n / log (X:ℝ) / n
def wave (X : ℕ) (u : ℝ) (n : ℕ) : ℂ := ((Λ n / log (X:ℝ) : ℝ):ℂ) * signal u n
def waveSum (X : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) :=
  ∑ n ∈ band X a b, ξ n * wave X u n

variable {X q n : ℕ} {a b u ε : ℝ} {ξ : ℕ → ℂ}

theorem log_nat_nonnegative (n : ℕ) : 0 ≤ log (n:ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

theorem logIndex_nonneg (X n : ℕ) : 0 ≤ logIndex X n :=
  div_nonneg (log_nat_nonnegative _) (log_nat_nonnegative _)

theorem logIndex_mul {d n : ℕ} (X : ℕ) (hd : 0 < d) (hn : 0 < n) :
    logIndex X (d*n) = logIndex X d + logIndex X n := by
  unfold logIndex
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity),add_div]

theorem vm_nonneg (X n : ℕ) : 0 ≤ vm X n :=
  div_nonneg (div_nonneg (lambda_nonnegative _) (log_nat_nonnegative _)) (by positivity)

@[simp] theorem vm_one (X : ℕ) : vm X 1 = 0 := by simp [vm]
@[simp] theorem wave_one (X : ℕ) (u : ℝ) : wave X u 1 = 0 := by simp [wave]

@[simp] theorem norm_wave (X : ℕ) (u : ℝ) (n : ℕ) : ‖wave X u n‖ = vm X n := by
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (div_nonneg (lambda_nonnegative _) (log_nat_nonnegative _)),norm_signal,← div_eq_mul_inv]
  rfl

theorem Twist.wave_le (hξ : Twist q ξ) (X : ℕ) (u : ℝ) (n : ℕ) :
    ‖ξ n * wave X u n‖ ≤ vm X n := by
  rw [norm_mul,norm_wave]
  exact mul_le_of_le_one_left (vm_nonneg _ _) (hξ.bound _)

theorem Twist.waveSum_le (hξ : Twist q ξ) (X : ℕ) (a b u : ℝ) :
    ‖waveSum X a b ξ u‖ ≤ ∑ n ∈ band X a b, vm X n :=
  norm_sum_le_of_le _ (fun n _ => hξ.wave_le X u n)

theorem vm_band_pos (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |(∑ n ∈ band X a b, vm X n) - (b-a)| ≤ ε :=
  mertens_transfer (f := Λ) lambda_mertens he

theorem band_nonpos_sum {M : Type} [AddCommMonoid M] {F : ℕ → M}
    (hx : 1 < (X:ℝ)) (hF : F 1 = 0) (hb : b ≤ 0) :
    (∑ n ∈ band X a b, F n) = 0 := by
  apply sum_eq_zero
  intro n hn
  have hp : 0 < n := (mem_log_band hx hn).1
  have h₁ := (mem_Ioc.mp hn).2
  have h₂ : (X:ℝ)^b ≤ 1 :=
    (rpow_le_rpow_of_exponent_le hx.le hb).trans_eq (rpow_zero _)
  have h₃ : n ≤ 1 := by
    have hn' := (Nat.cast_le.mpr h₁).trans ((Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^b)).trans h₂)
    exact_mod_cast hn'
  rwa [show n=1 by omega]

theorem band_start_zero {M : Type} [AddCommMonoid M] {F : ℕ → M}
    (hx : 1 < (X:ℝ)) (hF : F 1 = 0) (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∑ n ∈ band X a b, F n) = ∑ n ∈ band X 0 b, F n := by
  rw [← band_split F hx.le ha hb,band_nonpos_sum hx hF le_rfl,zero_add]

structure BandControl (X : ℕ) (ε : ℝ) : Prop where
  base : 1 < (X:ℝ)
  mass : ∀ a b : ℝ, a ≤ b → (∑ n ∈ band X a b, vm X n) ≤ b-a+ε
  powers : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    (∑ n ∈ band X a b with ¬ n.Prime, vm X n) ≤ ε

theorem band_control (he : 0 < ε) : ∀ᶠ X : ℕ in atTop, BandControl X ε := by
  filter_upwards [vm_band_pos (half_pos he),mertens_band (half_pos he),eventually_ge_atTop 2]
    with X h h' hx
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  refine ⟨hx',?_,?_⟩
  · intro a b hab
    rcases le_total b 0 with hb | hb
    · rw [band_nonpos_sum hx' (vm_one _) hb]
      linarith
    rcases le_total 0 a with ha | ha
    · linarith [(abs_le.mp (h a b ha hab)).2]
    rw [band_start_zero hx' (vm_one _) ha hb]
    linarith [(abs_le.mp (h 0 b le_rfl hb)).2]
  · intro a b ha hab
    have h₁ := (abs_le.mp (h a b ha hab)).2
    have h₂ := (abs_le.mp (h' a b ha hab)).1
    have heq : (∑ n ∈ band X a b with n.Prime, vm X n) =
        ∑ n ∈ band X a b with n.Prime, log (n:ℝ) / log (X:ℝ) / n := by
      refine sum_congr rfl (fun n hn => ?_)
      rw [vm, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
    rw [← sum_filter_add_sum_filter_not (band X a b) Nat.Prime, heq] at h₁
    linarith only [h₁,h₂]

theorem BandControl.wave (h : BandControl X ε) (hξ : Twist q ξ) (hab : a ≤ b) (u : ℝ) :
    ‖waveSum X a b ξ u‖ ≤ b-a+ε :=
  (hξ.waveSum_le _ _ _ _).trans (h.mass a b hab)

theorem wave_prime (h : BandControl X ε) (hξ : Twist q ξ) (ha : 0 ≤ a) (hab : a ≤ b)
    (u : ℝ) :
    ‖waveSum X a b ξ u -
      ∑ p ∈ band X a b with p.Prime,
        ((log (p:ℝ) / log (X:ℝ) : ℝ) : ℂ) * ξ p * signal u p‖ ≤ ε := by
  have he : (∑ n ∈ band X a b with n.Prime, ξ n * wave X u n) =
      ∑ p ∈ band X a b with p.Prime,
        ((log (p:ℝ) / log (X:ℝ) : ℝ) : ℂ) * ξ p * signal u p := by
    refine sum_congr rfl (fun n hn => ?_)
    rw [wave, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
    ring
  rw [waveSum,← sum_filter_add_sum_filter_not (band X a b) Nat.Prime,← he, add_sub_cancel_left]
  exact (norm_sum_le_of_le _ (fun n _ => hξ.wave_le X u n)).trans (h.powers a b ha hab)

end Erdos470.Elementary
end
end

/- ## ProdPeak -/
section
/-
# A finite peak polynomial on the closed unit disk

The Fejér polynomial has diagonal contribution at most 1/K. A quadratic
estimate in the degree controls the loss in terms of 1 minus the real part,
including for twists with modulus smaller than one.
-/
open Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def peak (K : ℕ) (z : ℂ) : ℝ := ‖∑ i ∈ range K, z^i‖^2 / (K:ℝ)^2

variable {z : ℂ} {K : ℕ}

theorem peak_nonneg (K : ℕ) (z : ℂ) : 0 ≤ peak K z := by unfold peak; positivity

private theorem peak_pow_norm (hz : ‖z‖ ≤ 1) (m : ℕ) :
    ‖z^m-1‖ ≤ (m:ℝ)*‖z-1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, show z^m*z-1 = (z^m-1)*z + (z-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih) le_rfl

private theorem peak_norm_sq (hz : ‖z‖ ≤ 1) : ‖z-1‖^2 ≤ 2*(1-z.re) := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq]
  simp only [map_one, mul_one]
  nlinarith [norm_nonneg z]

private theorem peak_pow_re (hz : ‖z‖ ≤ 1) (m : ℕ) :
    1 - (z^m).re ≤ (m:ℝ)^2 * (1-z.re) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcross : -((z^m-1)*(z-1)).re ≤ 2*m*(1-z.re) := by
      apply (neg_le_abs _).trans
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (peak_pow_norm hz m) (norm_nonneg _)).trans
      linarith [mul_le_mul_of_nonneg_left (peak_norm_sq hz) (show 0 ≤ (m:ℝ) by positivity)]
    rw [pow_succ, Nat.cast_succ]
    have hid : (z^m*z).re = (z^m).re + z.re - 1 + ((z^m-1)*(z-1)).re := by
      rw [show z^m*z = z^m + z - 1 + (z^m-1)*(z-1) by ring]
      simp only [Complex.add_re,Complex.sub_re,Complex.one_re]
    linarith

theorem peak_lower (hK : 0 < K) (hz : ‖z‖ ≤ 1) :
    1 - 2*(K:ℝ)^2 * (1-z.re) ≤ peak K z := by
  have hk : 0 < (K:ℝ) := by positivity
  have hr : 0 ≤ 1-z.re := sub_nonneg.mpr ((Complex.re_le_norm z).trans hz)
  have h : (K:ℝ)*(1 - (K:ℝ)^2 * (1-z.re)) ≤ (∑ i ∈ range K, z^i).re := by
    rw [Complex.re_sum]
    calc
      _ = ∑ _ ∈ range K, (1 - (K:ℝ)^2 * (1-z.re)) := by
        rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have h' := (peak_pow_re hz i).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (mem_range.mp hi).le) 2) hr)
        linarith
  have h₁ := mul_le_mul_of_nonneg_left (h.trans (Complex.re_le_norm _)) hk.le
  rw [peak, le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (‖∑ i ∈ range K, z^i‖ - (K:ℝ))]

private theorem peak_re_expansion {ι : Type} (S : Finset ι) (w : ι → ℝ) (f : ι → ℂ) (K : ℕ) :
    (∑ n ∈ S, w n * ‖∑ i ∈ range K, f n^i‖^2) =
      ∑ i ∈ range K, ∑ j ∈ range K,
        (∑ n ∈ S, (w n:ℂ) * (f n^i * conj (f n^j))).re := by
  have h n : w n * ‖∑ i ∈ range K, f n^i‖^2 =
      ((w n:ℂ) * ((∑ i ∈ range K, f n^i) * conj (∑ j ∈ range K, f n^j))).re := by
    rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [h, map_sum, sum_mul_sum, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

theorem peak_sum_upper {ι : Type} (S : Finset ι) (w : ι → ℝ) (f : ι → ℂ) {ε : ℝ}
    (hK : 0 < K) (he : 0 ≤ ε) (hw : ∀ n ∈ S, 0 ≤ w n) (hf : ∀ n ∈ S, ‖f n‖ ≤ 1)
    (hcorr : ∀ i ∈ range K, ∀ j ∈ range K, i ≠ j →
      ‖∑ n ∈ S, (w n:ℂ) * (f n^i * conj (f n^j))‖ ≤ ε) :
    (∑ n ∈ S, w n * peak K (f n)) ≤ (∑ n ∈ S, w n) / K + ε := by
  have hk : 0 < (K:ℝ) := by positivity
  have hpt (i : ℕ) (hi : i ∈ range K) (j : ℕ) (hj : j ∈ range K) :
      (∑ n ∈ S, (w n:ℂ) * (f n^i * conj (f n^j))).re ≤
        (if i = j then ∑ n ∈ S, w n else 0) + ε := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl,Complex.re_sum]
      apply le_add_of_le_of_nonneg _ he
      apply sum_le_sum
      intro n hn
      rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq,norm_pow]
      exact mul_le_of_le_one_right (hw n hn)
        (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (hf n hn)))
    · rw [if_neg hij,zero_add]
      exact (Complex.re_le_norm _).trans (hcorr i hi j hj hij)
  simp_rw [peak, ← mul_div_assoc]
  rw [← Finset.sum_div, peak_re_expansion, div_le_iff₀ (by positivity)]
  apply (sum_le_sum (fun i hi => sum_le_sum (hpt i hi))).trans_eq
  have hrow (i : ℕ) (hi : i ∈ range K) :
      (∑ j ∈ range K, ((if i = j then ∑ n ∈ S, w n else 0) + ε)) =
      (∑ n ∈ S, w n) + K * ε := by
    rw [sum_add_distrib,sum_ite_eq,if_pos hi,sum_const,card_range,nsmul_eq_mul]
  rw [sum_congr rfl hrow,sum_const,card_range,nsmul_eq_mul]
  field_simp

private theorem peak_rotate (s : ℂ) : ∃ α : ℂ, ‖α‖ ≤ 1 ∧ α*s = (‖s‖:ℂ) := by
  by_cases hs : s = 0
  · exact ⟨0,by simp,by simp [hs]⟩
  have h₁ := norm_ne_zero_iff.mpr hs
  have h₂ : (‖s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁
  refine ⟨conj s / ‖s‖, ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self h₁]
  · rw [div_mul_eq_mul_div, mul_comm (conj s), Complex.mul_conj',
      div_eq_iff h₂, pow_two]

theorem peak_norm_le {ι : Type} (S : Finset ι) (w : ι → ℝ) (f : ι → ℂ) {U : ℝ}
    (hK : 0 < K) (hw : ∀ n ∈ S, 0 ≤ w n) (hf : ∀ n ∈ S, ‖f n‖ ≤ 1)
    (hpeak : ∀ α : ℂ, ‖α‖ ≤ 1 → (∑ n ∈ S, w n * peak K (α*f n)) ≤ U) :
    2*(K:ℝ)^2 * ‖∑ n ∈ S, (w n:ℂ) * f n‖ ≤
      (2*(K:ℝ)^2-1) * (∑ n ∈ S, w n) + U := by
  obtain ⟨α,hα,hrot⟩ := peak_rotate (∑ n ∈ S, (w n:ℂ) * f n)
  have hid : ‖∑ n ∈ S, (w n:ℂ) * f n‖ = ∑ n ∈ S, w n * (α*f n).re := by
    rw [← Complex.ofReal_re ‖_‖, ← hrot, Finset.mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro n _
    rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hid]
  apply le_trans _ (add_le_add le_rfl (hpeak α hα))
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hz : ‖α * f n‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hα (norm_nonneg _) (hf n hn)
  linarith [mul_le_mul_of_nonneg_left (peak_lower hK hz) (hw n hn)]

end Erdos470.Elementary
end
end

/- ## ProdUpperPeak -/
section
/-
# The peak polynomial against the upper sieve

Each off-diagonal term is the same sieve transform evaluated at a
nonzero integer multiple of the original frequency.
-/
open Finset Filter Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {X q K i j z R : ℕ} {a b t u B ε : ℝ} {ξ : ℕ → ℂ} {c : ℕ → ℝ}

private theorem peak_phase_pow (x : ℝ) (m : ℕ) :
    (phase x)^m = phase ((m:ℝ) * x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,ih,← phase_add,Nat.cast_succ,add_mul,one_mul]

private theorem peak_correlation (X : ℕ) (a b : ℝ) (R : ℕ) (c : ℕ → ℝ)
    (ξ : ℕ → ℂ) (u : ℝ) (i j : ℕ) :
    (∑ n ∈ band X a b, ((divisorSum R c n / (n:ℝ):ℝ):ℂ) *
      ((ξ n * phase (u * log (n:ℝ)))^i * conj ((ξ n * phase (u * log (n:ℝ)))^j))) =
      sieveSum ((X:ℝ)^a) ((X:ℝ)^b) R c
        (fun n => ξ n^i * conj (ξ n^j)) (((i:ℝ)-j)*u) := by
  rw [band_eq_block,sieveSum]
  apply sum_congr rfl
  intro n _
  rw [signal,show ((i:ℝ)-j)*u * log (n:ℝ) =
    i*(u*log (n:ℝ))-j*(u*log (n:ℝ)) by ring, phase_sub,
    mul_pow,mul_pow,peak_phase_pow,peak_phase_pow,map_mul]
  push_cast
  ring

private theorem peak_frequency (hX : K ≤ X) (hi : i ∈ range K) (hj : j ∈ range K)
    (hij : i ≠ j) (C : ℝ) (ht : t ≤ |u|) (hu : |u| ≤ (X:ℝ)^C) :
    t ≤ |((i:ℝ)-j)*u| ∧ |((i:ℝ)-j)*u| ≤ (X:ℝ)^(C+1) := by
  rw [mem_range] at hi hj
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hgap : 1 ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne hij with h|h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith [neg_le_abs ((i:ℝ)-j)]
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self ((i:ℝ)-j)]
  have hlim : |(i:ℝ)-j| ≤ X := by
    have hi' : (i:ℝ) ≤ X := by exact_mod_cast (show i ≤ X by omega)
    have hj' : (j:ℝ) ≤ X := by exact_mod_cast (show j ≤ X by omega)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i],
      by linarith [Nat.cast_nonneg (α:=ℝ) j]⟩
  rw [abs_mul,Real.rpow_add hx,Real.rpow_one,mul_comm ((X:ℝ)^C)]
  exact ⟨ht.trans (le_mul_of_one_le_left (abs_nonneg _) hgap),
    mul_le_mul hlim hu (abs_nonneg _) hx.le⟩

theorem peak_sieve (hK : 0 < K) (ha : 0 < a) (hab : a ≤ b) (hB : 0 ≤ B)
    (C : ℝ) (hq : 0 < q) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ z R : ℕ, ∀ c : ℕ → ℝ,
      HarmonicUpper X z a B R c → ∀ ξ : ℕ → ℂ, Twist q ξ →
      ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      (∑ n ∈ band X a b, divisorSum R c n / (n:ℝ) *
        peak K (ξ n * phase (u * log (n:ℝ)))) ≤
      (∑ n ∈ band X a b, divisorSum R c n / (n:ℝ)) / K + ε := by
  filter_upwards [sieve_cancel ha (ha.le.trans hab) hB (C+1) hq ht he,
    eventually_ge_atTop K] with X h hX
  intro z R c hc ξ hξ u hut hu
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hK.trans_le hX
  apply peak_sum_upper _ _ _ hK he.le
  · exact fun n _ => div_nonneg (hc.nonneg n) (by positivity)
  · intro n _
    rw [norm_mul,norm_phase,mul_one]
    exact hξ.bound n
  intro i hi j hj hij
  rw [peak_correlation]
  have hfreq := peak_frequency hX hi hj hij C hut hu
  exact h _ _ le_rfl (Real.rpow_le_rpow_of_exponent_le hx hab) le_rfl
    R hc.level c hc.bound hc.nonneg hc.mass hc.mean _
    ((hξ.pow i).mul (hξ.pow j).adjoint) _ hfreq.1 hfreq.2

private theorem peak_prime_weight (hX : 1 < (X:ℝ)) (ha : 0 < a) (hb : b ≤ 2*a)
    (hc : HarmonicUpper X ⌊(X:ℝ)^a⌋₊ a B R c) {p : ℕ}
    (hp : p ∈ band X a b) (hp' : p.Prime) :
    log (p:ℝ) / log (X:ℝ) / p ≤ 2 * a * (divisorSum R c p / p) := by
  have hrough : Rough ⌊(X:ℝ)^a⌋₊ p := by
    intro r hr hle hd
    have h := (Nat.prime_dvd_prime_iff_eq hr hp').mp hd
    exact (mem_Ioc.mp hp).1.not_ge (h ▸ hle)
  have h₁ : 1 ≤ divisorSum R c p := by
    have h := hc.upper p
    rwa [rho,if_pos hrough] at h
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp'.pos
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hsize : (p:ℝ) ≤ (X:ℝ)^b := (Nat.cast_le.mpr (mem_Ioc.mp hp).2).trans
    (Nat.floor_le (by positivity))
  have hlog := Real.log_le_log hp₀ hsize
  rw [Real.log_rpow hx₀] at hlog
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((((div_le_iff₀ (Real.log_pos hX)).mpr hlog).trans hb).trans
    (le_mul_of_one_le_right (by positivity) h₁)) hp₀.le

private theorem peak_mass_arithmetic {K : ℕ} {M r η ε : ℝ}
    (hK : 0 < K) (hK' : 4*M ≤ (K:ℝ)) (hr : 0 ≤ r)
    (ha : 0 < a) (he : 0 < ε) (hη : η = ε/(8*a)) :
    2*a * ((M/a * r + η)/K + η) ≤ r/2 + ε/2 := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk₀ : 0 < (K:ℝ) := by linarith
  have hη' : 0 ≤ η := by rw [hη]; positivity
  have h₁ : 2*a * (M/a * r / K) ≤ r/2 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hK' hr]
  have h₂ := mul_le_mul_of_nonneg_left (div_le_self hη' hk)
    (show 0 ≤ 2*a by positivity)
  have h₃ : 4*a*η = ε/2 := by rw [hη]; field_simp; norm_num
  rw [add_div]
  linarith

theorem peak_prime_upper {M : ℝ} (hK : 0 < K) (hK' : 4*M ≤ (K:ℝ))
    (hM : 1 ≤ M) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*a) (C : ℝ)
    (hq : 0 < q) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ R : ℕ, ∀ c : ℕ → ℝ,
      HarmonicUpper X ⌊(X:ℝ)^a⌋₊ a (M/a) R c → ∀ ξ : ℕ → ℂ, Twist q ξ →
      ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      (∑ p ∈ band X a b with p.Prime, log (p:ℝ) / log (X:ℝ) / p *
        peak K (ξ p * phase (u * log (p:ℝ)))) ≤ (b-a)/2 + ε/2 := by
  let η := ε / (8*a)
  have hη : 0 < η := by unfold η; positivity
  have hB : 0 ≤ M/a := div_nonneg (by linarith) ha.le
  filter_upwards [peak_sieve hK ha hab hB C hq ht hη,
    harmonic_upper_mass ha hab hB,neg_power_eventually (show 0 < a/3 by positivity) hη,
    eventually_ge_atTop 2] with X hs hm hn hX
  intro R c hc ξ hξ u hut hu
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hm' := (hm _ R c hc).trans (add_le_add le_rfl hn)
  have hsum := (hs _ R c hc ξ hξ u hut hu).trans
    (add_le_add (div_le_div_of_nonneg_right hm' (by positivity)) le_rfl)
  apply le_trans _ (peak_mass_arithmetic hK hK' (sub_nonneg.mpr hab) ha he (rfl : η = _))
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime _)
    (fun n _ _ => mul_nonneg (by positivity) (mul_nonneg
      (div_nonneg (hc.nonneg _) (by positivity)) (peak_nonneg _ _))))
  apply sum_le_sum
  intro p hp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (peak_prime_weight hx ha hb hc (mem_filter.mp hp).1 (mem_filter.mp hp).2)
    (peak_nonneg _ _)

end Erdos470.Elementary
end
end

/- ## ProdStrict -/
section
/-
# A strict bound for a prime logarithmic measure

The loss is uniform over the exponent intervals b ≤ 2a. The same
constant works for all twists bounded by one on the given residue ring.
-/
open Finset Filter Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

private theorem peak_strict_arithmetic {K : ℕ} {M L r ε : ℝ}
    (hK : 0 < K) (he : 0 < ε) (hm : M ≤ r + ε/2)
    (h : 2*(K:ℝ)^2 * L ≤ (2*(K:ℝ)^2-1)*M + (r/2 + ε/2)) :
    L ≤ (1 - 1/(4*(K:ℝ)^2))*r + ε := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk₀ : 0 < (K:ℝ) := by linarith
  have h₁ : 0 ≤ 2*(K:ℝ)^2 - 1 := by nlinarith
  have h₂ := h.trans (add_le_add (mul_le_mul_of_nonneg_left hm h₁) le_rfl)
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2*(K:ℝ)^2 by positivity)).mp
  have hid : 2*(K:ℝ)^2 * (1 - 1/(4*(K:ℝ)^2)) = 2*(K:ℝ)^2 - 1/2 := by
    field_simp
    ring
  rw [mul_add, ← mul_assoc, hid]
  linarith [show 0 ≤ (K:ℝ)^2 * ε by positivity]

theorem prime_strict {q : ℕ} (hq : 0 < q) (C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧ ∀ a b : ℝ, 0 < a → a < b → b ≤ 2*a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ ξ : ℕ → ℂ, Twist q ξ →
      ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖∑ p ∈ band X a b with p.Prime,
        ((log (p:ℝ) / log (X:ℝ) : ℝ) : ℂ) * ξ p * signal u p‖ ≤ D*(b-a)+ε := by
  obtain ⟨M,hM,hupper⟩ := harmonic_upper
  obtain ⟨K,hK⟩ := exists_nat_gt (4*M)
  have hk : 0 < K := Nat.cast_pos.mp (by linarith : 0 < (K:ℝ))
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  refine ⟨1 - 1/(4*(K:ℝ)^2), ?_, ?_, ?_⟩
  · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
  · exact sub_lt_self _ (by positivity)
  intro a b ha hab hb ε he
  filter_upwards [hupper a a ha le_rfl,
    peak_prime_upper hk hK.le hM ha hab.le hb C hq ht he,
    mertens_band (half_pos he),eventually_ge_atTop 2] with X hu hp hm hX
  obtain ⟨R,c,hc⟩ := hu
  intro ξ hξ u hut hu'
  let S := (band X a b).filter Nat.Prime
  let w (p : ℕ) := log (p:ℝ) / log (X:ℝ) / p
  let f (p : ℕ) := ξ p * phase (u * log (p:ℝ))
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hw (p : ℕ) (h : p ∈ S) : 0 ≤ w p := by
    have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast (mem_filter.mp h).2.one_lt)
    have hl' := Real.log_pos hx
    unfold w
    positivity
  have hf (p : ℕ) (_ : p ∈ S) : ‖f p‖ ≤ 1 := by
    rw [show f p = _ from rfl,norm_mul,norm_phase,mul_one]
    exact hξ.bound p
  have heq : (∑ p ∈ band X a b with p.Prime,
      ((log (p:ℝ) / log (X:ℝ) : ℝ) : ℂ) * ξ p * signal u p) =
      ∑ p ∈ S, (w p:ℂ) * f p := by
    apply sum_congr rfl
    intro p _
    unfold signal f w
    push_cast
    ring
  have hm' : (∑ p ∈ S, w p) ≤ b-a + ε/2 := by
    have := (abs_le.mp (hm a b ha.le hab.le)).2
    unfold S w
    linarith
  rw [heq]
  apply peak_strict_arithmetic hk he hm'
  apply peak_norm_le S w f hk hw hf
  intro α hα
  have h := hp R c hc _ ((Twist.const hα q).mul hξ) u hut hu'
  simp only [f]
  simpa only [mul_assoc] using h

end Erdos470.Elementary
end
end

/- ## HUniform -/
section
/-
# Uniformity on moving intervals

First concatenate fixed short intervals. An approximation by finitely many
endpoints, using Mertens on the displaced strips, then yields uniformity
for the arbitrary endpoints needed in the bilinear form.
-/

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

def WaveEstimate (q : ℕ) (C t D a b ε : ℝ) (X : ℕ) : Prop :=
  ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
    ‖waveSum X a b ξ u‖ ≤ D*(b-a)+ε

def FixedWave (q : ℕ) (C t D a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, WaveEstimate q C t D a b ε X

def UniformWave (q : ℕ) (C t D B ε : ℝ) (X : ℕ) : Prop :=
  ∀ a b : ℝ, a ≤ b → b ≤ B → WaveEstimate q C t D a b ε X

def Slope (q : ℕ) (C t D : ℝ) : Prop :=
  ∀ B ε : ℝ, 0 < B → 0 < ε → ∀ᶠ X : ℕ in atTop, UniformWave q C t D B ε X

variable {q X : ℕ} {C t D a b c B ε : ℝ} {ξ : ℕ → ℂ}

theorem wave_add (hx : 1 ≤ (X:ℝ)) (hab : a ≤ b) (hbc : b ≤ c) (ξ : ℕ → ℂ) (u : ℝ) :
    waveSum X a b ξ u + waveSum X b c ξ u = waveSum X a c ξ u :=
  band_split _ hx hab hbc

theorem WaveEstimate.append (h₁ : WaveEstimate q C t D a b ε X)
    {ε' : ℝ} (h₂ : WaveEstimate q C t D b c ε' X)
    (hx : 1 ≤ (X:ℝ)) (hab : a ≤ b) (hbc : b ≤ c) :
    WaveEstimate q C t D a c (ε+ε') X := by
  intro ξ hξ u ht hu
  rw [← wave_add hx hab hbc ξ u]
  exact (norm_add_le _ _).trans ((add_le_add (h₁ ξ hξ u ht hu)
    (h₂ ξ hξ u ht hu)).trans_eq (by ring))

theorem FixedWave.append (h₁ : FixedWave q C t D a b) (h₂ : FixedWave q C t D b c)
    (hab : a ≤ b) (hbc : b ≤ c) :
    FixedWave q C t D a c := by
  intro ε he
  filter_upwards [h₁ _ (half_pos he),h₂ _ (half_pos he),eventually_ge_atTop 1]
    with X h₁ h₂ hX
  simpa only [add_halves] using h₁.append h₂ (by exact_mod_cast hX) hab hbc

@[simp] theorem wave_self (X : ℕ) (a u : ℝ) (ξ : ℕ → ℂ) : waveSum X a a ξ u = 0 := by
  simp [waveSum,band]

theorem fixed_self (q : ℕ) (C t D a : ℝ) : FixedWave q C t D a a := by
  intro ε he
  exact Eventually.of_forall (fun X ξ _ u _ _ => by simp [he.le])

private theorem fixed_from_short {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ a b : ℝ, 0 < a → a < b → b-a ≤ θ*a → FixedWave q C t D a b)
    (ha : 0 < a) (hab : a < b) : FixedWave q C t D a b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(θ*a))
  have hp : 0 < (n:ℝ) := (div_pos (sub_pos.mpr hab) (by positivity)).trans hn
  let r := (b-a)/n
  have hr : 0 < r := div_pos (sub_pos.mpr hab) hp
  have hr' : r ≤ θ*a := (div_le_iff₀ hp).mpr (by linarith [(div_lt_iff₀ (by positivity)).mp hn])
  have H (k : ℕ) : FixedWave q C t D a (a+k*r) := by
    induction k with
    | zero => simpa using fixed_self q C t D a
    | succ k ih =>
      have h₀ : a ≤ a+k*r := le_add_of_nonneg_right (by positivity)
      have h₁ : a+k*r < a+(k.succ:ℝ)*r := by rw [Nat.cast_succ]; linarith
      have h₂ : a+(k.succ:ℝ)*r-(a+k*r) ≤ θ*(a+k*r) := by
        rw [Nat.cast_succ]
        linarith [mul_le_mul_of_nonneg_left h₀ hθ.le]
      exact ih.append (h _ _ (ha.trans_le h₀) h₁ h₂) h₀ h₁.le
  simpa only [r, mul_div_cancel₀ _ hp.ne',add_sub_cancel] using H n

private theorem fixed_from_positive (hd : 0 ≤ D)
    (h : ∀ a b : ℝ, 0 < a → a < b → FixedWave q C t D a b)
    (ha : 0 ≤ a) (hab : a ≤ b) : FixedWave q C t D a b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact fixed_self _ _ _ _ _
  rcases ha.eq_or_lt with rfl | ha
  · intro ε he
    let r := min (ε/4) (b/2)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have hr' : r < b := (min_le_right _ _).trans_lt (by linarith)
    filter_upwards [h r b hr hr' _ (half_pos he),band_control (by positivity : 0 < ε/4)]
      with X h₁ h₂
    intro ξ hξ u ht hu
    rw [← wave_add h₂.base.le hr.le hr'.le]
    exact (norm_add_le _ _).trans ((add_le_add (h₂.wave hξ hr.le u)
      (h₁ ξ hξ u ht hu)).trans (by
      linarith only [mul_nonneg hd hr.le,show r ≤ ε/4 from min_le_left _ _]))
  exact h _ _ ha hab

private theorem wave_shift (hx : 1 ≤ (X:ℝ)) {a' b' : ℝ}
    (ha : a' ≤ a) (hb : b' ≤ b) (hab : a ≤ b) (hab' : a' ≤ b') (ξ : ℕ → ℂ) (u : ℝ) :
    waveSum X a b ξ u =
      waveSum X a' b' ξ u + waveSum X b' b ξ u - waveSum X a' a ξ u := by
  rw [wave_add hx hab' hb,← wave_add hx ha hab,add_sub_cancel_left]

theorem BandControl.displace (h : BandControl X ε) {a' b' : ℝ}
    (ha : a' ≤ a) (hb : b' ≤ b) (hab : a ≤ b) (hab' : a' ≤ b')
    (hξ : Twist q ξ) (u : ℝ) :
    ‖waveSum X a b ξ u - waveSum X a' b' ξ u‖ ≤ (b-b'+ε) + (a-a'+ε) := by
  rw [wave_shift h.base.le ha hb hab hab' ξ u, sub_right_comm,add_sub_cancel_left]
  exact (norm_sub_le _ _).trans (add_le_add (h.wave hξ hb u) (h.wave hξ ha u))

private theorem grid_near (ha : 0 ≤ a) (he : 0 < ε) :
    (⌊a/ε⌋₊:ℝ)*ε ≤ a ∧ a ≤ (⌊a/ε⌋₊:ℝ)*ε + ε :=
  ⟨(le_div_iff₀ he).mp (Nat.floor_le (by positivity)),
    by linarith [(div_lt_iff₀ he).mp (Nat.lt_floor_add_one (a/ε))]⟩

private theorem wave_grid (hd : 0 ≤ D) (hd' : D ≤ 1) (he : 0 < ε)
    (hc : BandControl X ε)
    (h : ∀ i ∈ Icc 0 ⌊B/ε⌋₊, ∀ j ∈ Icc i ⌊B/ε⌋₊,
      WaveEstimate q C t D (i*ε) (j*ε) ε X)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ B) :
    WaveEstimate q C t D a b (6*ε) X := by
  intro ξ hξ u ht hu
  have ha' := grid_near ha he
  have hb' := grid_near (ha.trans hab) he
  have hi := Nat.floor_mono (div_le_div_of_nonneg_right hab he.le)
  have hj := Nat.floor_mono (div_le_div_of_nonneg_right hb he.le)
  have h₁ := h _ (mem_Icc.mpr ⟨Nat.zero_le _,hi.trans hj⟩)
    _ (mem_Icc.mpr ⟨hi,hj⟩) ξ hξ u ht hu
  have h₂ := hc.displace ha'.1 hb'.1 hab
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) he.le) hξ u
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₂ h₁).trans (by
    linarith only [ha'.1,ha'.2,hb'.1,hb'.2,mul_le_mul_of_nonneg_right hd' he.le,
      mul_le_mul_of_nonneg_left
        (show (⌊b/ε⌋₊:ℝ)*ε-(⌊a/ε⌋₊:ℝ)*ε ≤ b-a+ε by linarith) hd]))

theorem slope_of_fixed (hd : 0 ≤ D) (hd' : D ≤ 1)
    (h : ∀ a b : ℝ, 0 < a → a < b → FixedWave q C t D a b) :
    Slope q C t D := by
  intro B ε _ he
  let r := ε/6
  have hr : 0 < r := by unfold r; positivity
  have hg : ∀ᶠ X : ℕ in atTop,
      ∀ i ∈ Icc 0 ⌊B/r⌋₊, ∀ j ∈ Icc i ⌊B/r⌋₊,
        WaveEstimate q C t D (i*r) (j*r) r X := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (eventually_all_finset _).mpr
    intro j hj
    exact fixed_from_positive hd h (by positivity) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_Icc.mp hj).1) hr.le) _ hr
  filter_upwards [hg,band_control hr] with X hg hc
  intro a b hab hb
  have h₀ (x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b) :
      WaveEstimate q C t D x b ε X := by
    simpa only [show 6*r = ε by unfold r; ring] using wave_grid hd hd' hr hc hg hx hxb hb
  rcases le_total 0 a with ha | ha
  · exact h₀ a ha hab
  intro ξ hξ u ht hu
  rcases le_total b 0 with hb | hb
  · rw [waveSum,band_nonpos_sum hc.base (by simp) hb,norm_zero]
    exact add_nonneg (mul_nonneg hd (sub_nonneg.mpr hab)) he.le
  · rw [waveSum,band_start_zero hc.base (by simp) ha hb]
    exact (h₀ 0 le_rfl hb ξ hξ u ht hu).trans
      (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ha) hd) le_rfl)

theorem slope_of_narrow (hd : 0 ≤ D) (hd' : D ≤ 1)
    (h : ∀ η : ℝ, 0 < η → ∃ θ : ℝ, 0 < θ ∧
      ∀ a b : ℝ, 0 < a → a < b → b-a ≤ θ*a → FixedWave q C t (D+η) a b) :
    Slope q C t D := by
  apply slope_of_fixed hd hd'
  intro a b ha hab ε he
  let η := ε/2/(b-a)
  have hη : 0 < η := div_pos (half_pos he) (sub_pos.mpr hab)
  obtain ⟨θ,hθ,h₁⟩ := h η hη
  have h₂ := fixed_from_short hθ h₁ ha hab _ (half_pos he)
  have h₃ : (D+η)*(b-a)+ε/2 = D*(b-a)+ε := by
    unfold η
    rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  exact h₂.mono (fun X hX ξ hξ u ht hu => (hX ξ hξ u ht hu).trans_eq h₃)

theorem slope_strict (hq : 0 < q) (C : ℝ) (ht : 0 < t) :
    ∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧ Slope q C t D := by
  obtain ⟨D,hd,hd',h⟩ := prime_strict hq C ht
  refine ⟨D,hd,hd',slope_of_fixed hd hd'.le ?_⟩
  intro a b ha hab
  refine fixed_from_short (θ := 1) zero_lt_one ?_ ha hab
  intro x y hx hxy hxy' ε he
  filter_upwards [h x y hx hxy (by linarith) _ (half_pos he),band_control (half_pos he)]
    with X hX hc
  intro ξ hξ u ht hu
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add
    (wave_prime hc hξ hx.le hxy.le u) (hX ξ hξ u ht hu)).trans_eq (by ring))

end Erdos470.Elementary
end
end

/- ## HDouble -/
section
/-
# The bilinear estimate with arbitrary periodic coefficients

Freeze the first logarithmic coordinate on a short bin. The remaining
inner sum is a periodic function of the first integer. Dividing it by
its uniform bound makes it an admissible multiplier in the outer sum.
-/

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

def sectionWave (X : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u x : ℝ) (d : ℕ) : ℂ :=
  waveSum X (a-x) (b-x) (fun m => ξ (d*m)) u

def doubleTerm (X : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) (d : ℕ) : ℂ :=
  sectionWave X a b ξ u (logIndex X d) d * wave X u d

def doubleWave (X : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ d ∈ band X 0 b, doubleTerm X a b ξ u d

def firstWave (X : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ band X a b, (logIndex X n:ℂ) * (ξ n * wave X u n)

variable {q X : ℕ} {C t D a b x y u ε : ℝ} {ξ : ℕ → ℂ}

private theorem section_wave_estimate (hξ : Twist q ξ) (hD : 0 ≤ D)
    (he : 0 < ε) (h : UniformWave q C t D b ε X)
    (ht : t ≤ |u|) (hu : |u| ≤ (X:ℝ)^C) (hab : a ≤ b) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ b) :
    ‖∑ d ∈ band X x y, sectionWave X a b ξ u x d * wave X u d‖ ≤
      (D*(b-a)+ε)*(D*(y-x)+ε) := by
  let g := sectionWave X a b ξ u x
  let A := D*(b-a)+ε
  have ha : 0 < A := add_pos_of_nonneg_of_pos (mul_nonneg hD (sub_nonneg.mpr hab)) he
  have hac : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hg : Twist q (fun d => g d / (A:ℂ)) := by
    constructor
    · intro d
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_le_iff₀ ha,one_mul]
      exact (h (a-x) (b-x) (by linarith) (by linarith) _ (hξ.scale d) u ht hu).trans_eq
        (by unfold A; ring)
    · intro d e hde
      unfold g sectionWave waveSum
      refine congrArg (fun z : ℂ => z/(A:ℂ)) (sum_congr rfl ?_)
      intro m _
      dsimp only
      rw [hξ.congr (d*m) (e*m) (by rw [Nat.mul_mod,Nat.mul_mod e m,hde])]
  have h₁ := h x y hxy hy _ hg u ht hu
  have h₂ : (∑ d ∈ band X x y, sectionWave X a b ξ u x d * wave X u d) =
      (A:ℂ) * waveSum X x y (fun d => g d/(A:ℂ)) u := by
    rw [waveSum,mul_sum]
    refine sum_congr rfl (fun d _ => ?_)
    rw [← mul_assoc,mul_div_cancel₀ _ hac]
  rw [h₂,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left h₁ ha.le

private theorem section_wave_error (hξ : Twist q ξ) (h : BandControl X ε)
    (hab : a ≤ b) (hxy : x ≤ y) (u : ℝ) :
    ‖(∑ d ∈ band X x y, sectionWave X a b ξ u x d * wave X u d) -
       ∑ d ∈ band X x y, doubleTerm X a b ξ u d‖ ≤ 2*(y-x+ε)^2 := by
  have hm := h.mass x y hxy
  have hp := (sum_nonneg (fun n _ => vm_nonneg X n)).trans hm
  rw [← sum_sub_distrib]
  have he : ∀ d ∈ band X x y,
      ‖sectionWave X a b ξ u x d * wave X u d - doubleTerm X a b ξ u d‖ ≤
        2*(y-x+ε)*vm X d := by
    intro d hd
    obtain ⟨_,hl,hu⟩ := mem_log_band h.base hd
    change x < logIndex X d at hl
    change logIndex X d ≤ y at hu
    unfold doubleTerm sectionWave
    rw [← sub_mul,norm_mul,norm_wave]
    apply mul_le_mul_of_nonneg_right _ (vm_nonneg _ _)
    exact (h.displace (show a-logIndex X d ≤ a-x by linarith)
      (show b-logIndex X d ≤ b-x by linarith) (by linarith) (by linarith)
      (hξ.scale d) u).trans (by linarith)
  refine (norm_sum_le_of_le _ he).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*(y-x+ε))).trans_eq (by ring)

private theorem bin_cost {L r : ℝ} (_hD : 0 ≤ D) (hD' : D ≤ 1)
    (hl : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    2*(r+r^2)^2 + (D*L+r^2)*(D*r+r^2) ≤ D^2 * L * r + (L+10)*r^2 := by
  have h₁ : r^2 ≤ r := by nlinarith
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ r+r^2)
    (show r+r^2 ≤ 2*r by linarith) 2
  have h₃ : D*r ≤ 1 := mul_le_one₀ hD' hr hr'
  have h₄ := mul_le_mul_of_nonneg_right hD' (show 0 ≤ L*r^2 by positivity)
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_right h₃ (sq_nonneg r),
    mul_le_mul_of_nonneg_right (h₁.trans hr') (sq_nonneg r)]

private theorem uniform_double_bins {r : ℝ} (hξ : Twist q ξ) (hD : 0 ≤ D) (hD' : D ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hc : BandControl X (r^2))
    (h : UniformWave q C t D b (r^2) X)
    (ht : t ≤ |u|) (hu : |u| ≤ (X:ℝ)^C) (hab : a ≤ b) (n : ℕ) (hn : n*r ≤ b) :
    ‖∑ d ∈ band X 0 (n*r), doubleTerm X a b ξ u d‖ ≤
      n * (D^2 * (b-a) * r + (b-a+10)*r^2) := by
  induction n with
  | zero => simp [band]
  | succ n ih =>
    have hx : (n:ℝ)*r ≤ (n.succ:ℝ)*r := by rw [Nat.cast_succ]; linarith
    have hx' : 0 ≤ (n:ℝ)*r := by positivity
    have he := section_wave_estimate hξ hD (sq_pos_of_pos hr) h ht hu hab hx' hx hn
    have he' := section_wave_error hξ hc hab hx u
    rw [norm_sub_rev] at he'
    have h₁ := (norm_le_norm_sub_add _ _).trans (add_le_add he' he)
    rw [show (n.succ:ℝ)*r-(n:ℝ)*r = r by rw [Nat.cast_succ]; ring] at h₁
    rw [← band_split _ hc.base.le hx' hx]
    exact (norm_add_le _ _).trans ((add_le_add (ih (hx.trans hn))
      (h₁.trans (bin_cost hD hD' (sub_nonneg.mpr hab) hr.le hr'))).trans_eq
        (by push_cast; ring))

theorem Slope.double_bound (h : Slope q C t D) (hD : 0 ≤ D) (hD' : D ≤ 1)
    (hab : a ≤ b) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ,
      t ≤ |u| → |u| ≤ (X:ℝ)^C →
        ‖doubleWave X a b ξ u‖ ≤ D^2 * b * (b-a) + ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max b ((b-a+10)*b^2/ε))
  have hn₁ := (le_max_left _ _).trans_lt hn
  have hn₂ := (le_max_right _ _).trans_lt hn
  have hp := hb.trans hn₁
  let r := b/n
  have hr : 0 < r := div_pos hb hp
  have hr' : r ≤ 1 := (div_le_one hp).mpr hn₁.le
  have hnr : (n:ℝ)*r = b := mul_div_cancel₀ _ hp.ne'
  filter_upwards [h b _ hb (sq_pos_of_pos hr),band_control (sq_pos_of_pos hr)]
    with X hX hc
  intro ξ hξ u ht hu
  have h₁ := uniform_double_bins hξ hD hD' hr hr' hc hX ht hu hab n hnr.le
  rw [hnr] at h₁
  refine h₁.trans ?_
  have h₂ : (n:ℝ)*((b-a+10)*r^2) ≤ ε := by
    have h₃ : (n:ℝ)*((b-a+10)*r^2) = (b-a+10)*b^2/n := by
      unfold r
      field_simp
    rw [h₃,div_le_iff₀ hp]
    linarith only [(div_lt_iff₀ he).mp hn₂]
  rw [mul_add,show (n:ℝ)*(D^2*(b-a)*r) = D^2*b*(b-a) by
    linear_combination D^2*(b-a)*hnr]
  exact add_le_add le_rfl h₂

theorem first_wave_approx (hc : BandControl X ε) (hξ : Twist q ξ) (hab : a ≤ b) (u : ℝ) :
    ‖(a:ℂ)*waveSum X a b ξ u - firstWave X a b ξ u‖ ≤
      (b-a)*(b-a+ε) := by
  rw [waveSum,firstWave,mul_sum,← sum_sub_distrib]
  have h (n : ℕ) (hn : n ∈ band X a b) :
      ‖(a:ℂ)*(ξ n * wave X u n) - (logIndex X n:ℂ)*(ξ n * wave X u n)‖ ≤
        (b-a)*vm X n := by
    obtain ⟨_,hl,hu⟩ := mem_log_band hc.base hn
    change a < logIndex X n at hl
    change logIndex X n ≤ b at hu
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hl.le)]
    exact mul_le_mul (by linarith) (hξ.wave_le _ _ _) (norm_nonneg _)
      (sub_nonneg.mpr hab)
  refine (norm_sum_le_of_le _ h).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hc.mass _ _ hab) (sub_nonneg.mpr hab)

end Erdos470.Elementary
end
end

/- ## HContract -/
section
/-
# Iterating the Selberg contraction
-/

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

/-- Normalized harmonic Selberg identity (11), in the moving-frequency range. -/
def HasSelberg (q : ℕ) (C t : ℝ) : Prop :=
  ∀ a b ε : ℝ, 0 < a → a < b → 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖firstWave X a b ξ u + doubleWave X a b ξ u‖ ≤ ε

variable {q X : ℕ} {C t D a b η ε : ℝ}

private theorem contract_cost (_ha : 0 < a) (hab : a < b) (hD : D^2 ≤ 1)
    (h : b-a ≤ η/2*a) {r : ℝ} (hr : (b-a+2)*r = a*ε) :
    (b-a)*(b-a+r)+(r+(D^2*b*(b-a)+r)) ≤ a*((D^2+η)*(b-a)+ε) := by
  have h₁ := mul_le_mul_of_nonneg_right hD (sq_nonneg (b-a))
  have h₂ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hab.le)
  linarith only [h₁,h₂,hr]

theorem Slope.square (hs : HasSelberg q C t) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (h : Slope q C t D) : Slope q C t (D^2) := by
  have hD := pow_le_one₀ hd hd' (n := 2)
  refine slope_of_narrow (sq_nonneg D) hD ?_
  intro η hη
  refine ⟨η/2,half_pos hη,?_⟩
  intro a b ha hab hwidth ε he
  let r := a*ε/(b-a+2)
  have hr : 0 < r := div_pos (by positivity) (by linarith)
  have hr' : (b-a+2)*r = a*ε := mul_div_cancel₀ _ (by linarith)
  filter_upwards [band_control hr,h.double_bound hd hd' hab.le (ha.trans hab) hr,
    hs a b r ha hab hr] with X hc hh hs
  intro ξ hξ u ht hu
  have h₁ := first_wave_approx hc hξ hab.le u
  have h₂ := hh ξ hξ u ht hu
  have h₃ := hs ξ hξ u ht hu
  have h₄ := (norm_sub_le _ _).trans (add_le_add h₃ h₂)
  rw [add_sub_cancel_right] at h₄
  have h₅ := (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₄)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at h₅
  exact (mul_le_mul_iff_right₀ ha).mp (h₅.trans (contract_cost ha hab hD hwidth hr'))

theorem Slope.iterate (hs : HasSelberg q C t) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (h : Slope q C t D) (n : ℕ) : Slope q C t (D^(2^n)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_mul]
    exact ih.square hs (by positivity) (pow_le_one₀ hd hd')

theorem wave_slope_zero (hq : 0 < q) (ht : 0 < t) (hs : HasSelberg q C t) :
    Slope q C t 0 := by
  obtain ⟨D,hd,hd',h⟩ := slope_strict hq C ht
  refine slope_of_fixed le_rfl zero_le_one ?_
  intro a b ha hab ε he
  have ht₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  obtain ⟨n,hn⟩ := (ht₀.eventually_le_const (div_pos (half_pos he) (sub_pos.mpr hab))).exists
  have hn' : D^(2^n) * (b-a) ≤ ε/2 := (le_div_iff₀ (sub_pos.mpr hab)).mp hn
  filter_upwards [h.iterate hs hd hd'.le n b _ (ha.trans hab) (half_pos he)] with X hX
  intro ξ hξ u ht hu
  exact (hX _ _ hab.le le_rfl ξ hξ u ht hu).trans (by linarith)

end Erdos470.Elementary
end
end

/- ## HConvolution -/
section
/-
# Selberg's arithmetic identity and exact finite convolution sums
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section
namespace Erdos470.Elementary

def logWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => log (n:ℝ)*f n, by simp⟩

@[simp] theorem logWeight_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    logWeight f n = log (n:ℝ) * f n := rfl

theorem logWeight_mul (f g : ArithmeticFunction ℝ) :
    logWeight (f*g) = logWeight f * g + f * logWeight g := by
  apply ArithmeticFunction.ext
  intro n
  rw [logWeight_apply,ArithmeticFunction.add_apply,ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hm := mul_ne_zero_iff.mp (he ▸ hn : p.1*p.2 ≠ 0)
  rw [logWeight_apply, logWeight_apply,← he,Nat.cast_mul,
    log_mul (Nat.cast_ne_zero.mpr hm.1) (Nat.cast_ne_zero.mpr hm.2)]
  ring

theorem logWeight_zeta : logWeight (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [logWeight_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn,
      Nat.cast_one,mul_one,ArithmeticFunction.log_apply]

theorem selberg_identity :
    logWeight Λ + Λ * Λ = (μ : ArithmeticFunction ℝ) * logWeight ArithmeticFunction.log := by
  calc
    _ = (logWeight Λ * (ζ : ArithmeticFunction ℝ) + Λ * ArithmeticFunction.log) *
        (μ : ArithmeticFunction ℝ) := by
      rw [add_mul,mul_assoc,ArithmeticFunction.coe_zeta_mul_coe_moebius,mul_one,
        mul_assoc,ArithmeticFunction.log_mul_moebius_eq_vonMangoldt]
    _ = _ := by
      rw [← logWeight_zeta,← logWeight_mul, ArithmeticFunction.vonMangoldt_mul_zeta,
        logWeight_zeta,mul_comm]

theorem rho_mul (z m n : ℕ) : rho z (m*n) = rho z m * rho z n := by
  have he : Rough z (m*n) ↔ Rough z m ∧ Rough z n :=
    ⟨fun h => ⟨h.of_dvd (dvd_mul_right _ _),h.of_dvd (dvd_mul_left _ _)⟩,
      fun h => h.1.mul h.2⟩
  simp only [rho,he]
  split_ifs <;> simp_all

variable {X m d : ℕ} {a b : ℝ}

theorem mem_shift_band (hx : 1 < (X:ℝ)) (hd : 0 < d) (hm : 0 < m) :
    m ∈ band X (a-logIndex X d) (b-logIndex X d) ↔ d*m ∈ band X a b := by
  rw [mem_log_band_iff hx hm,mem_log_band_iff hx (Nat.mul_pos hd hm)]
  change a - logIndex X d < logIndex X m ∧ logIndex X m ≤ b - logIndex X d ↔
    a < logIndex X (d*m) ∧ logIndex X (d*m) ≤ b
  rw [logIndex_mul X hd hm]
  constructor <;> intro h <;> constructor <;> linarith

theorem positive_band {X n : ℕ} {a b : ℝ} (hn : n ∈ band X a b) : 0 < n :=
  (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1

theorem band_convolution_sum {M : Type} [AddCommMonoid M] (hx : 1 < (X:ℝ)) (a b : ℝ)
    (f : ℕ → ℕ → M) :
    (∑ n ∈ band X a b, ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ d ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, ∑ m ∈ band X (a-logIndex X d) (b-logIndex X d), f d m := by
  have h (n : ℕ) (hn : n ∈ band X a b) :
      (∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ d ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, if d ∣ n then f d (n/d) else 0 := by
    rw [Nat.sum_divisorsAntidiagonal f,prefix_dvd (positive_band hn) (mem_Ioc.mp hn).2,
      sum_filter]
  rw [sum_congr rfl h, sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd' : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter]
  symm
  refine sum_bij (fun m _ => d*m) ?_ ?_ ?_ ?_
  · intro m hm
    exact mem_filter.mpr ⟨(mem_shift_band hx hd' (positive_band hm)).mp hm,dvd_mul_right _ _⟩
  · exact fun m _ n _ h => Nat.eq_of_mul_eq_mul_left hd' h
  · intro n hn
    obtain ⟨hn,⟨m,rfl⟩⟩ := mem_filter.mp hn
    have hm := Nat.pos_of_dvd_of_pos (dvd_mul_left m d) (positive_band hn)
    exact ⟨m,(mem_shift_band hx hd' hm).mpr hn,rfl⟩
  · intro m hm
    rw [Nat.mul_div_cancel_left _ hd']

/-- A harmonic convolution after twisting and removing primes up to z. -/
theorem harmonic_convolution (hx : 1 < (X:ℝ)) (a b : ℝ) (z : ℕ)
    (ξ : ℕ → ℂ) (u : ℝ) (f g : ArithmeticFunction ℝ) :
    (∑ n ∈ band X a b, (((f*g) n:ℝ):ℂ) * rho z n * ξ n * signal u n) =
      ∑ d ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, (f d:ℂ) * rho z d * signal u d *
        ∑ m ∈ band X (a-logIndex X d) (b-logIndex X d),
          (g m:ℂ) * rho z m * ξ (d*m) * signal u m := by
  let F := fun d m : ℕ => (f d:ℂ) * rho z d * signal u d *
    ((g m:ℂ) * rho z m * ξ (d*m) * signal u m)
  have he := band_convolution_sum hx a b F
  simp only [mul_sum]
  refine Eq.trans ?_ he
  refine sum_congr rfl (fun n hn => ?_)
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul,sum_mul,sum_mul]
  refine sum_congr rfl (fun p hp => ?_)
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, rho_mul, signal_mul,
    Complex.ofReal_mul,Complex.ofReal_mul]
  unfold F
  ring

def siftTwist (z : ℕ) (ξ : ℕ → ℂ) (n : ℕ) := (rho z n:ℂ) * ξ n

def weightedRough (X z : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ band X a b, (logIndex X n:ℂ)^2 * (siftTwist z ξ n * signal u n)

def logRough (X z : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ band X a b, (logIndex X n:ℂ) * (siftTwist z ξ n * signal u n)

def roughRHS (X z : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ d ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, (μ d:ℂ) * rho z d * signal u d *
    weightedRough X z (a-logIndex X d) (b-logIndex X d) (fun m => ξ (d*m)) u

theorem sum_zero_one {M : Type} [AddCommMonoid M]
    {f : ℕ → M} (hx : 1 ≤ (X:ℝ)) (hb : 0 ≤ b) (hf : f 1 = 0) :
    (∑ n ∈ band X 0 b, f n) = ∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, f n := by
  simpa [hf] using band_prefix X 0 b f hx hb

theorem double_conv_identity (hx : 1 < (X:ℝ)) (a : ℝ) (hb : 0 ≤ b)
    (ξ : ℕ → ℂ) (u : ℝ) :
    doubleWave X a b ξ u =
      ∑ n ∈ band X a b, (((Λ * Λ) n:ℝ):ℂ) * ξ n * signal u n / (log (X:ℝ):ℂ)^2 := by
  let F := fun d m : ℕ => ξ (d*m) * wave X u m * wave X u d
  have h : doubleTerm X a b ξ u 1 = 0 := by simp [doubleTerm]
  rw [doubleWave, sum_zero_one hx.le hb h]
  simp only [doubleTerm,sectionWave,waveSum,sum_mul]
  rw [← band_convolution_sum hx a b F]
  refine sum_congr rfl (fun n hn => ?_)
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul,sum_mul,sum_div]
  refine sum_congr rfl (fun p hp => ?_)
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1,signal_mul]
  unfold F wave
  push_cast
  ring

theorem rough_single_identity (hx : 1 < (X:ℝ)) (a b : ℝ) (z : ℕ)
    (ξ : ℕ → ℂ) (u : ℝ) :
    logRough X z a b ξ u =
      ∑ d ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, (rho z d:ℂ) * signal u d *
        waveSum X (a-logIndex X d) (b-logIndex X d)
          (siftTwist z (fun m => ξ (d*m))) u := by
  have he := harmonic_convolution hx a b z ξ u (ζ : ArithmeticFunction ℝ) Λ
  rw [ArithmeticFunction.zeta_mul_vonMangoldt] at he
  trans ((∑ n ∈ band X a b,
      (ArithmeticFunction.log n:ℂ) * rho z n * ξ n * signal u n) / (log (X:ℝ):ℂ))
  · rw [logRough, sum_div]
    exact sum_congr rfl (fun n hn => by
      unfold logIndex siftTwist
      rw [ArithmeticFunction.log_apply]
      push_cast
      ring)
  rw [he,sum_div]
  refine sum_congr rfl (fun d hd => ?_)
  have hd' : d ≠ 0 := (show 0 < d from (mem_Icc.mp hd).1).ne'
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hd', Nat.cast_one,
    Complex.ofReal_one,one_mul,waveSum,mul_sum,mul_sum,sum_div]
  exact sum_congr rfl (fun m _ => by unfold wave siftTwist; push_cast; ring)

theorem rough_selberg_identity (hx : 1 < (X:ℝ)) (a : ℝ) (hb : 0 ≤ b)
    (z : ℕ) (ξ : ℕ → ℂ) (u : ℝ) :
    firstWave X a b (siftTwist z ξ) u + doubleWave X a b (siftTwist z ξ) u =
      roughRHS X z a b ξ u := by
  have he := harmonic_convolution hx a b z ξ u (μ : ArithmeticFunction ℝ)
    (logWeight ArithmeticFunction.log)
  rw [← selberg_identity] at he
  trans ((∑ n ∈ band X a b,
      (((logWeight Λ + Λ * Λ) n:ℝ):ℂ) * rho z n * ξ n * signal u n) /
        (log (X:ℝ):ℂ)^2)
  · rw [firstWave,double_conv_identity hx a hb,← sum_add_distrib,sum_div]
    refine sum_congr rfl (fun n hn => ?_)
    rw [ArithmeticFunction.add_apply,logWeight_apply]
    unfold logIndex siftTwist wave
    push_cast
    ring
  rw [he,roughRHS,sum_div]
  refine sum_congr rfl (fun d hd => ?_)
  rw [ArithmeticFunction.intCoe_apply,weightedRough,mul_sum,mul_sum,sum_div]
  refine sum_congr rfl (fun m hm => ?_)
  rw [logWeight_apply,ArithmeticFunction.log_apply]
  unfold logIndex siftTwist
  push_cast
  ring

end Erdos470.Elementary
end
end

/- ## HLoss -/
section
/-
# Removing the roughness condition on von Mangoldt sums
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace Erdos470.Elementary

variable {X B₀ q z n d : ℕ} {a b δ ε x y u : ℝ} {ξ : ℕ → ℂ}

theorem band_subset_prefix (hx : 1 ≤ (X:ℝ)) (hy : y ≤ b) :
    band X x y ⊆ Icc 1 ⌊(X:ℝ)^b⌋₊ := by
  intro n hn
  exact mem_Icc.mpr ⟨positive_band hn,
    (mem_Ioc.mp hn).2.trans (Nat.floor_mono (rpow_le_rpow_of_exponent_le hx hy))⟩

theorem BandControl.initialRange (hc : BandControl X ε) (hb : 0 ≤ b) :
    (∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, vm X n) ≤ b + ε := by
  rw [← sum_zero_one hc.base.le hb (vm_one _)]
  simpa only [sub_zero] using hc.mass 0 b hb

theorem BandControl.slice (hc : BandControl X ε) (hb : 0 ≤ b) (hy : y ≤ b) :
    (∑ n ∈ band X x y, vm X n) ≤ b + ε :=
  (sum_le_sum_of_subset_of_nonneg (band_subset_prefix hc.base.le hy)
    (fun n _ _ => vm_nonneg _ n)).trans (hc.initialRange hb)

theorem rho_prime_large (hp : n.Prime) (hz : z < n) : rho z n = 1 := by
  have hr : Rough z n := by
    intro p hpp hpz hpn
    have he := (Nat.prime_dvd_prime_iff_eq hpp hp).mp hpn
    omega
  exact if_pos hr

theorem rho_zero_small (hn : 1 < n) (hz : n ≤ z) : rho z n = 0 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  exact if_neg (fun hr : Rough z n =>
    hr p hp ((Nat.le_of_dvd (by omega) hd).trans hz) hd)

def lostMass (X z n : ℕ) := (1-rho z n) * vm X n

theorem lostMass_nonneg (X z n : ℕ) : 0 ≤ lostMass X z n :=
  mul_nonneg (sub_nonneg.mpr (rho_le_one _ _)) (vm_nonneg _ _)

theorem lostMass_le (X z n : ℕ) : lostMass X z n ≤ vm X n :=
  mul_le_of_le_one_left (vm_nonneg _ _) (sub_le_self _ (rho_nonneg _ _))

theorem BandControl.loss_tail (hc : BandControl X ε) (hd : 0 ≤ δ) (hb : δ ≤ b) :
    (∑ n ∈ band X δ b, lostMass X ⌊(X:ℝ)^δ⌋₊ n) ≤ ε := by
  refine le_trans ?_ (hc.powers δ b hd hb)
  rw [sum_filter]
  apply sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  · rw [if_neg (not_not.mpr hp),lostMass,rho_prime_large hp (mem_Ioc.mp hn).1,
      sub_self,zero_mul]
  · rw [if_pos hp]
    exact lostMass_le _ _ _

theorem BandControl.loss_prefix (hc : BandControl X ε) (hd : 0 ≤ δ) (hb : δ ≤ b) :
    (∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, lostMass X ⌊(X:ℝ)^δ⌋₊ n) ≤ δ+2*ε := by
  rw [← band_prefix _ δ b _ hc.base.le hb]
  refine (add_le_add
    (sum_le_sum (fun i _ => lostMass_le _ _ i)) (hc.loss_tail hd hb)).trans ?_
  exact (add_le_add (hc.initialRange hd) le_rfl).trans_eq (by ring)

theorem BandControl.loss_slice (hc : BandControl X ε) (hd : 0 ≤ δ) (hb : δ ≤ b)
    (hy : y ≤ b) :
    (∑ n ∈ band X x y, lostMass X ⌊(X:ℝ)^δ⌋₊ n) ≤ δ+2*ε :=
  (sum_le_sum_of_subset_of_nonneg (band_subset_prefix hc.base.le hy)
    (fun n _ _ => lostMass_nonneg _ _ n)).trans (hc.loss_prefix hd hb)

theorem sift_norm (hξ : Twist q ξ) (z n : ℕ) : ‖siftTwist z ξ n‖ ≤ 1 := by
  rw [siftTwist,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rho_nonneg _ _)]
  exact mul_le_one₀ (rho_le_one _ _) (norm_nonneg _) (hξ.bound _)

theorem wave_loss_term (hξ : Twist q ξ) (X z n : ℕ) (u : ℝ) :
    ‖ξ n * wave X u n - siftTwist z ξ n * wave X u n‖ ≤ lostMass X z n := by
  rw [show ξ n * wave X u n - siftTwist z ξ n * wave X u n =
      ((1-rho z n:ℝ):ℂ) * (ξ n * wave X u n) by unfold siftTwist; push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (rho_le_one _ _))]
  exact mul_le_mul_of_nonneg_left (hξ.wave_le X u n) (sub_nonneg.mpr (rho_le_one _ _))

theorem wave_loss (hξ : Twist q ξ) (X z : ℕ) (a b u : ℝ) :
    ‖waveSum X a b ξ u - waveSum X a b (siftTwist z ξ) u‖ ≤
      ∑ n ∈ band X a b, lostMass X z n := by
  rw [waveSum,waveSum,← sum_sub_distrib]
  exact norm_sum_le_of_le _ (fun n _ => wave_loss_term hξ X z n u)

theorem BandControl.first_loss (hc : BandControl X ε)
    (hd : 0 ≤ δ) (hb : δ ≤ b) (hξ : Twist q ξ) (a u : ℝ) :
    ‖firstWave X a b ξ u - firstWave X a b (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u‖ ≤ b*(δ+2*ε) := by
  have hb' := hd.trans hb
  rw [firstWave,firstWave,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hc.loss_slice (x := a) hd hb le_rfl) hb')
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro n hn
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (logIndex_nonneg _ _)]
  exact mul_le_mul (mem_log_band hc.base hn).2.2 (wave_loss_term hξ X _ n u)
    (norm_nonneg _) hb'

private theorem section_sift (X z d : ℕ) (ξ : ℕ → ℂ) (a b x u : ℝ) :
    sectionWave X a b (siftTwist z ξ) u x d =
      (rho z d:ℂ) * waveSum X (a-x) (b-x) (siftTwist z (fun m => ξ (d*m))) u := by
  simp only [sectionWave,waveSum,mul_sum,siftTwist,rho_mul,Complex.ofReal_mul,mul_assoc]

private theorem BandControl.double_term_loss (hc : BandControl X ε)
    (hd : 0 ≤ δ) (hb : δ ≤ b) (hξ : Twist q ξ) (a u : ℝ) (d : ℕ) :
    ‖doubleTerm X a b ξ u d - doubleTerm X a b (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u d‖ ≤
      (δ+2*ε) * vm X d + (b+ε) * lostMass X ⌊(X:ℝ)^δ⌋₊ d := by
  let z := ⌊(X:ℝ)^δ⌋₊
  let A := sectionWave X a b ξ u (logIndex X d) d
  let B := waveSum X (a-logIndex X d) (b-logIndex X d)
    (siftTwist z (fun m => ξ (d*m))) u
  have hy : b-logIndex X d ≤ b := sub_le_self _ (logIndex_nonneg _ _)
  have h₁ : ‖A-B‖ ≤ δ+2*ε :=
    (wave_loss (hξ.scale d) X z _ _ _).trans (hc.loss_slice hd hb hy)
  have h₂ : ‖B‖ ≤ b+ε := by
    refine le_trans ?_ (hc.slice (x := a-logIndex X d) (hd.trans hb) hy)
    apply norm_sum_le_of_le
    intro m _
    rw [norm_mul,norm_wave]
    exact mul_le_of_le_one_left (vm_nonneg _ _) (sift_norm (hξ.scale d) z m)
  have h₃ : ‖A - (rho z d:ℂ) * B‖ ≤ δ+2*ε+(1-rho z d)*(b+ε) := by
    rw [show A - (rho z d:ℂ)*B = (A-B) + ((1-rho z d:ℝ):ℂ)*B by push_cast; ring]
    refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (rho_le_one _ _))]
    exact mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (rho_le_one _ _))
  rw [doubleTerm,doubleTerm, section_sift,← sub_mul,norm_mul,norm_wave]
  exact (mul_le_mul_of_nonneg_right h₃ (vm_nonneg _ _)).trans_eq
    (by unfold lostMass z; ring)

theorem BandControl.double_loss (hc : BandControl X ε) (he : 0 ≤ ε)
    (hd : 0 ≤ δ) (hb : δ ≤ b) (hξ : Twist q ξ) (a u : ℝ) :
    ‖doubleWave X a b ξ u - doubleWave X a b (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u‖ ≤
      2*(b+ε)*(δ+2*ε) := by
  have hb' := hd.trans hb
  rw [doubleWave,doubleWave,← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (fun d _ => hc.double_term_loss hd hb hξ a u d)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hc.slice hb' le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left (hc.loss_slice hd hb le_rfl) (by positivity))).trans_eq (by ring)

theorem BandControl.selberg_loss (hc : BandControl X δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hb : δ ≤ b) (hξ : Twist q ξ) (a u : ℝ) :
    ‖firstWave X a b ξ u + doubleWave X a b ξ u‖ ≤
      (9*b+6)*δ + ‖roughRHS X ⌊(X:ℝ)^δ⌋₊ a b ξ u‖ := by
  have h₁ := hc.first_loss hd hb hξ a u
  have h₂ := hc.double_loss hd hd hb hξ a u
  have h₃ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_comm,rough_selberg_identity hc.base a (hd.trans hb)] at h₃
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (h₃.trans (by nlinarith)) le_rfl)

theorem sift_wave_small (X : ℕ) (δ x y : ℝ) (hy : y ≤ δ) (hx : 1 ≤ (X:ℝ))
    (ξ : ℕ → ℂ) (u : ℝ) :
    waveSum X x y (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u = 0 := by
  apply sum_eq_zero
  intro n hn
  rcases Nat.eq_or_lt_of_le (show 1 ≤ n from positive_band hn) with h | h
  · simp [← h]
  · have h₁ := (mem_Icc.mp (band_subset_prefix hx hy hn)).2
    simp [siftTwist,rho_zero_small h h₁]

theorem sift_wave_cancel {C t : ℝ} (hc : BandControl X ε)
    (h : UniformWave q C t 0 b ε X) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hξ : Twist q ξ) (ht : t ≤ |u|) (hu : |u| ≤ (X:ℝ)^C)
    (hxy : x ≤ y) (hy : y ≤ b) :
    ‖waveSum X x y (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u‖ ≤ 2*ε := by
  have h₀ (r : ℝ) (hr : δ ≤ r) (hry : r ≤ y) :
      ‖waveSum X r y (siftTwist ⌊(X:ℝ)^δ⌋₊ ξ) u‖ ≤ 2*ε := by
    have h₁ := h r y hry hy ξ hξ u ht hu
    have hsub : band X r y ⊆ band X δ y := by
      intro i hi
      exact mem_Ioc.mpr ⟨(Nat.floor_mono (rpow_le_rpow_of_exponent_le hc.base.le hr)).trans_lt
        (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩
    have h₂ := (wave_loss hξ X ⌊(X:ℝ)^δ⌋₊ r y u).trans
      ((sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => lostMass_nonneg _ _ n)).trans
        (hc.loss_tail hd (hr.trans hry)))
    rw [norm_sub_rev] at h₂
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))
  rcases le_total y δ with h | h
  · rw [sift_wave_small X δ x y h hc.base.le,norm_zero]
    positivity
  rcases le_total δ x with h' | h'
  · exact h₀ x h' hxy
  rw [← wave_add hc.base.le h' h,sift_wave_small X δ x δ le_rfl hc.base.le,zero_add]
  exact h₀ δ le_rfl h

end Erdos470.Elementary
end
end

/- ## HRoughMass -/
section
/-
# Harmonic mass and the log-squared weight
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace Erdos470.Elementary

variable {X q z : ℕ} {a b δ h ε C t u K : ℝ} {ξ : ℕ → ℂ}

theorem rough_prefix_le_one (z : ℕ) :
    (∑ n ∈ Icc 1 z, rho z n / n) ≤ 1 := by
  by_cases hz : 1 ≤ z
  · rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hz⟩)]
    · simpa only [Nat.cast_one,div_one] using rho_le_one z 1
    intro n hn hne
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    rw [rho_zero_small (by omega : 1 < n) hu,zero_div]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hz),sum_empty]; exact zero_le_one

def roughCost (K b δ : ℝ) : ℝ := 2 + K*b/δ

theorem rough_cost_pos (hK : 0 ≤ K) (hb : 0 ≤ b) (hd : 0 < δ) :
    0 < roughCost K b δ := by unfold roughCost; positivity

theorem rough_prefix_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ δ b : ℝ, 0 < δ → δ ≤ b →
    ∀ᶠ X : ℕ in atTop, (∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, rho ⌊(X:ℝ)^δ⌋₊ n / n) ≤
      roughCost K b δ := by
  obtain ⟨K,hK,h⟩ := harmonic_upper
  have hK' : 0 < K := by linarith
  refine ⟨K,hK,?_⟩
  intro δ b hd hb
  have hu := harmonic_upper_mass hd hb (by positivity : 0 ≤ K/δ)
  filter_upwards [h δ δ hd le_rfl,hu,neg_power_eventually (by positivity : 0 < δ/3) zero_lt_one,
      eventually_ge_atTop 1] with X h hu hsmall hx
  obtain ⟨R,c,hc⟩ := h
  rw [← band_prefix X δ b _ (by exact_mod_cast hx) hb]
  have h₁ (n : ℕ) (_ : n ∈ band X δ b) :
      rho ⌊(X:ℝ)^δ⌋₊ n / n ≤ divisorSum R c n / n :=
    div_le_div_of_nonneg_right (hc.upper n) (Nat.cast_nonneg _)
  have h₂ := (sum_le_sum h₁).trans (hu _ _ _ hc)
  refine (add_le_add (rough_prefix_le_one _) h₂).trans ?_
  unfold roughCost
  rw [mul_sub,div_mul_cancel₀ _ hd.ne',div_mul_eq_mul_div]
  linarith

theorem rough_prefix_norm (hξ : Twist q ξ) (z n : ℕ) (u : ℝ) :
    ‖siftTwist z ξ n * signal u n‖ ≤ rho z n / n := by
  rw [norm_mul,siftTwist,norm_mul,norm_signal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rho_nonneg _ _),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (rho_nonneg _ _) (hξ.bound _))
    (by positivity)

theorem weightedRough_low (hx : 1 < (X:ℝ)) (_hh : 0 ≤ h) (hξ : Twist q ξ)
    (hb : b ≤ h) (a u : ℝ)
    (hm : (∑ n ∈ Icc 1 ⌊(X:ℝ)^h⌋₊, rho z n / n) ≤ K) :
    ‖weightedRough X z a b ξ u‖ ≤ h^2 * K := by
  have h₁ := sum_le_sum_of_subset_of_nonneg (band_subset_prefix (x := a) hx.le hb)
    (fun n _ _ => div_nonneg (rho_nonneg z n) (Nat.cast_nonneg (α := ℝ) n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁.trans hm) (sq_nonneg h))
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro n hn
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (logIndex_nonneg _ _)]
  exact mul_le_mul (pow_le_pow_left₀ (logIndex_nonneg X n)
    ((mem_log_band hx hn).2.2.trans hb) 2) (rough_prefix_norm hξ z n u)
    (norm_nonneg _) (sq_nonneg _)

theorem logIndex_cut (hx : 1 < (X:ℝ)) (a : ℝ) :
    a < logIndex X (cut ((X:ℝ)^a)) := by
  have hp : 0 < (X:ℝ) := by linarith
  rw [logIndex,lt_div_iff₀ (log_pos hx),← log_rpow hp]
  exact log_lt_log (by positivity) (lt_cut _)

theorem logIndex_succ (X : ℕ) {i : ℕ} (hi : 0 < i) :
    logIndex X i ≤ logIndex X (i+1) :=
  div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hi)
    (Nat.cast_le.mpr (Nat.le_succ _))) (log_nat_nonnegative _)

theorem band_partial (hx : 1 < (X:ℝ)) (hab : a ≤ b) {j : ℕ}
    (hj : j ∈ Icc (cut ((X:ℝ)^a)) (cut ((X:ℝ)^b))) :
    ∃ y : ℝ, a ≤ y ∧ y ≤ b ∧ Ico (cut ((X:ℝ)^a)) j = band X a y := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  rcases hl.eq_or_lt with he|hl
  · exact ⟨a,le_rfl,hab,by rw [← he,band_eq_block]; rfl⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hk : k ∈ band X a b := by
    rw [band_eq_block,block,mem_Ico]
    omega
  obtain ⟨hk',hl',hu'⟩ := mem_log_band hx hk
  refine ⟨logIndex X k,hl'.le,hu',?_⟩
  have hp : 0 < (X:ℝ) := by linarith
  have hpow : (X:ℝ)^logIndex X k = k := by
    rw [rpow_def_of_pos hp,logIndex,mul_div_cancel₀ _ (log_pos hx).ne',
      exp_log (Nat.cast_pos.mpr hk')]
  simp only [band_eq_block,hpow,block,cut,Nat.floor_natCast]

theorem abel_band (f : ℕ → ℂ) (w T : ℕ → ℝ) (hx : 1 < (X:ℝ)) (hab : a ≤ b)
    (hK : 0 ≤ K) (hf : ∀ y : ℝ, a ≤ y → y ≤ b → ‖∑ n ∈ band X a y, f n‖ ≤ K)
    (hb : |w (cut ((X:ℝ)^b))| ≤ T (cut ((X:ℝ)^b)))
    (hw : ∀ n ∈ band X a b, |w n - w (n+1)| ≤ T n - T (n+1)) :
    ‖∑ n ∈ band X a b, f n * w n‖ ≤ K * T (cut ((X:ℝ)^a)) := by
  rw [band_eq_block]
  apply abel_bound f (fun n => (w n:ℂ)) T (cut_mono (rpow_le_rpow_of_exponent_le hx.le hab)) hK
  · intro j hj
    obtain ⟨y,hy,hy',he⟩ := band_partial hx hab hj
    rw [he]
    exact hf y hy hy'
  · rwa [Complex.norm_real,Real.norm_eq_abs]
  · intro n hn
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hw n (by rwa [band_eq_block])

theorem harmonic_signal (X z : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) :
    harmonic X z a b ξ u = ∑ n ∈ band X a b, siftTwist z ξ n * signal u n := by
  simp only [harmonic,siftTwist,signal,mul_div_assoc]

theorem weightedRough_abel (hx : 1 < (X:ℝ)) (hab : a ≤ b) (hK : 0 ≤ K)
    (hf : ∀ y : ℝ, a ≤ y → y ≤ b → ‖harmonic X z a y ξ u‖ ≤ K) :
    ‖weightedRough X z a b ξ u‖ ≤ 2*b^2*K := by
  let w (n : ℕ) := min (b^2) ((logIndex X n)^2)
  let T (n : ℕ) := 2*b^2 - w n
  have he : weightedRough X z a b ξ u =
      ∑ n ∈ band X a b, (siftTwist z ξ n * signal u n) * w n := by
    refine sum_congr rfl (fun n hn => ?_)
    have h₁ : w n = (logIndex X n)^2 :=
      min_eq_right (pow_le_pow_left₀ (logIndex_nonneg X n) (mem_log_band hx hn).2.2 2)
    rw [h₁,Complex.ofReal_pow,mul_comm]
  rw [he,mul_comm _ K]
  have hn (n : ℕ) : 0 ≤ w n := le_min (sq_nonneg _) (sq_nonneg _)
  have hb (n : ℕ) : |w n| ≤ T n := by
    rw [abs_of_nonneg (hn n)]
    unfold T
    linarith only [show w n ≤ b^2 from min_le_left _ _]
  have hw (n : ℕ) (h : n ∈ band X a b) : |w n - w (n+1)| ≤ T n - T (n+1) := by
    have h' : w n ≤ w (n+1) := min_le_min le_rfl
      (pow_le_pow_left₀ (logIndex_nonneg _ _) (logIndex_succ _ (positive_band h)) 2)
    rw [abs_of_nonpos (sub_nonpos.mpr h')]
    unfold T
    linarith
  refine (abel_band _ w T hx hab hK ?_ (hb _) hw).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (hn _)) hK)
  intro y hy hy'
  rw [← harmonic_signal]
  exact hf y hy hy'

theorem harmonic_abel (hx : 1 < (X:ℝ)) (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    (hf : ∀ y : ℝ, a ≤ y → y ≤ b → ‖logRough X z a y ξ u‖ ≤ K) :
    ‖harmonic X z a b ξ u‖ ≤ K/a := by
  let w (n : ℕ) := (logIndex X n)⁻¹
  let f (n : ℕ) := (logIndex X n:ℂ) * (siftTwist z ξ n * signal u n)
  have he : harmonic X z a b ξ u = ∑ n ∈ band X a b, f n * w n := by
    rw [harmonic_signal]
    refine sum_congr rfl (fun n hn => ?_)
    have hn' : 0 < logIndex X n := ha.trans (mem_log_band hx hn).2.1
    have h : (logIndex X n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn'.ne'
    unfold f w
    rw [Complex.ofReal_inv,mul_comm (logIndex X n:ℂ),mul_inv_cancel_right₀ h]
  rw [he,div_eq_mul_inv]
  have hb (n : ℕ) : |w n| ≤ w n := (abs_of_nonneg (inv_nonneg.mpr (logIndex_nonneg _ _))).le
  have hw (n : ℕ) (h : n ∈ band X a b) : |w n - w (n+1)| ≤ w n - w (n+1) := by
    have hn : 0 < logIndex X n := ha.trans (mem_log_band hx h).2.1
    have hs := logIndex_succ X (positive_band h)
    exact (abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ (hn.trans_le hs) hn).mpr hs))).le
  refine (abel_band f w w hx hab hK hf (hb _) hw).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (ha.trans (logIndex_cut hx a)) ha).mpr (logIndex_cut hx a).le) hK

end Erdos470.Elementary
end
end

/- ## HRemainder -/
section
/-
# Uniform remainder estimate for the harmonic Selberg identity

Handle the inner log-squared sum below the sieve scale by harmonic mass.
Above that scale use Brun weights and partial summation.
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace Erdos470.Elementary

variable {X q R z : ℕ} {a b δ h t u ε K C B D x y A : ℝ} {ξ : ℕ → ℂ}
  {c v : ℕ → ℝ}

theorem harmonic_sieve_error (hc : HarmonicUpper X z h B R c)
    (hv : HarmonicError X z D R c v) (hξ : Twist q ξ) (x y u : ℝ) :
    ‖harmonic X z x y ξ u - sieveSum ((X:ℝ)^x) ((X:ℝ)^y) R c ξ u‖ ≤
      ∑ n ∈ block ((X:ℝ)^x) ((X:ℝ)^y), divisorSum R v n / n := by
  rw [norm_sub_rev,harmonic_signal,band_eq_block,sieveSum,← sum_sub_distrib]
  apply norm_sum_le_of_le
  intro n _
  rw [siftTwist,mul_assoc (rho z n:ℂ),← sub_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hc.upper n)),
    norm_mul,norm_signal,div_eq_mul_inv]
  exact mul_le_mul (hv.error n) (mul_le_of_le_one_left (by positivity) (hξ.bound _))
    (by positivity) (hv.nonneg hc n)

theorem rough_sieve_uniform (hq : 0 < q) (C : ℝ) (ht : 0 < t) (he : 0 < ε)
    (hh : 0 < h) (hb : h ≤ b) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ R c v,
      HarmonicUpper X ⌊(X:ℝ)^δ⌋₊ h B R c ∧ HarmonicError X ⌊(X:ℝ)^δ⌋₊ D R c v) :
    ∀ᶠ X : ℕ in atTop, ∀ x y : ℝ, h ≤ x → x ≤ y → y ≤ b →
    ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖harmonic X ⌊(X:ℝ)^δ⌋₊ x y ξ u‖ ≤ D*b+2*ε := by
  filter_upwards [hw,sieve_cancel hh (hh.le.trans hb) hB C hq ht he,
    sieve_mass_eventually hh hD,neg_power_eventually (by positivity : 0 < h/3) he,
    eventually_ge_atTop 2] with X hw hs hm hr hx
  obtain ⟨R,c,v,hc,hv⟩ := hw
  intro x y hhx hxy hyb ξ hξ u hut hu
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have h₁ := rpow_le_rpow_of_exponent_le hx'.le hhx
  have h₂ := rpow_le_rpow_of_exponent_le hx'.le hxy
  have h₃ := rpow_le_rpow_of_exponent_le hx'.le hyb
  have hs' := hs _ _ h₁ h₂ h₃ R hc.level c hc.bound hc.nonneg hc.mass hc.mean ξ hξ u hut hu
  have hm' := hm _ _ h₁ h₂ R hc.level v (hv.nonneg hc) hv.mass hv.mean
  rw [log_rpow hp,log_rpow hp,← sub_mul,mul_div_cancel_right₀ _ (log_pos hx').ne'] at hm'
  have hv' := (harmonic_sieve_error hc hv hξ x y u).trans hm'
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hv' hs').trans ?_)
  have h₄ := mul_le_mul_of_nonneg_left (show y-x ≤ b by linarith) hD
  linarith only [h₄,hr]

theorem weightedRough_split (hx : 1 < (X:ℝ)) (hh : 0 ≤ h) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hm : (∑ n ∈ Icc 1 ⌊(X:ℝ)^h⌋₊, rho z n / n) ≤ K)
    (hξ : Twist q ξ) (hxy : x ≤ y) (hy : y ≤ b)
    (hf : ∀ r s : ℝ, h ≤ r → r ≤ s → s ≤ b → ‖harmonic X z r s ξ u‖ ≤ A) :
    ‖weightedRough X z x y ξ u‖ ≤ h^2*K + 2*b^2*A := by
  have high (r : ℝ) (hr : h ≤ r) (hry : r ≤ y) :
      ‖weightedRough X z r y ξ u‖ ≤ 2*b^2*A :=
    (weightedRough_abel hx hry hA (fun s hs hsy => hf r s hr hs (hsy.trans hy))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ((hh.trans hr).trans hry) hy 2) (by norm_num)) hA)
  rcases le_total y h with h₁ | h₁
  · exact (weightedRough_low hx hh hξ h₁ x u hm).trans (le_add_of_nonneg_right (by positivity))
  rcases le_total h x with h₂ | h₂
  · exact (high x h₂ hxy).trans (le_add_of_nonneg_left (by positivity))
  have he : weightedRough X z x y ξ u = weightedRough X z x h ξ u + weightedRough X z h y ξ u :=
    (band_split _ hx.le h₂ h₁).symm
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add (weightedRough_low hx hh hξ le_rfl x u hm) (high h le_rfl h₁))

theorem norm_moebius_le (d : ℕ) : ‖(μ d : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

theorem roughRHS_bound (hab : a ≤ b) (hξ : Twist q ξ) (hA : 0 ≤ A)
    (hm : (∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, rho z n / n) ≤ K)
    (hf : ∀ x y : ℝ, x ≤ y → y ≤ b → ∀ f : ℕ → ℂ, Twist q f →
      ‖weightedRough X z x y f u‖ ≤ A) :
    ‖roughRHS X z a b ξ u‖ ≤ K * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hA)
  rw [sum_mul]
  apply norm_sum_le_of_le
  intro d _
  rw [norm_mul]
  refine mul_le_mul ?_ (hf _ _ (sub_le_sub hab le_rfl) (sub_le_self _ (logIndex_nonneg X d))
    _ (hξ.scale d)) (norm_nonneg _) (div_nonneg (rho_nonneg z d) (Nat.cast_nonneg _))
  rw [norm_mul,norm_signal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rho_nonneg _ _),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (rho_nonneg z d) (norm_moebius_le d)) (by positivity)

/-- Losses from deleting small prime factors, summing the low range absolutely,
and applying the majorant on the high range, respectively. -/
def selbergCost (K b h δ D ε : ℝ) :=
  (9*b+6)*δ + roughCost K b δ * (h^2*roughCost K h δ + 2*b^2*(D*b+2*ε))

theorem selberg_cost_bound (hq : 0 < q) (C : ℝ) (ht : 0 < t) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hh : δ ≤ h) (hb : h ≤ b) (hab : a ≤ b)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hm : ∀ r : ℝ, δ ≤ r → ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Icc 1 ⌊(X:ℝ)^r⌋₊, rho ⌊(X:ℝ)^δ⌋₊ n / n) ≤ roughCost K r δ)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ R c v,
      HarmonicUpper X ⌊(X:ℝ)^δ⌋₊ h B R c ∧ HarmonicError X ⌊(X:ℝ)^δ⌋₊ D R c v) :
    ∀ᶠ X : ℕ in atTop, ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖firstWave X a b ξ u + doubleWave X a b ξ u‖ ≤ selbergCost K b h δ D ε := by
  have h₀ := hd.trans_le hh
  have hb' := h₀.trans_le hb
  have hK' := rough_cost_pos hK h₀.le hd
  filter_upwards [band_control hd,hm h hh,hm b (hh.trans hb),
    rough_sieve_uniform hq C ht he h₀ hb hB hD hw] with X hc h₁ h₂ h₃
  intro ξ hξ u hut hu
  refine (hc.selberg_loss hd.le hd' (hh.trans hb) hξ a u).trans
    (add_le_add le_rfl (roughRHS_bound hab hξ ?_ h₂ ?_))
  · positivity
  intro x y hxy hy f hf
  exact weightedRough_split hc.base h₀.le hK'.le (by positivity) h₁ hf hxy hy
    (fun r s hr hrs hs => h₃ r s hr hrs hs f hf u hut hu)

end Erdos470.Elementary
end
end

/- ## HSelberg -/
section
/-
# Choosing the roughness and sieve scales

Put r = 1/L, h = r³ and δ = r⁴/60. Then 20Lδ = h/3.
The low range contributes O(r) and the high range O(r²), even after
the cost of outer harmonic summation. All choices precede the X limit.
-/

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {q : ℕ} {b K t ε r F E : ℝ}

private theorem exp_cost {x : ℝ} (hx : 0 < x) :
    exp (-x) ≤ (Nat.factorial 10 : ℝ) * (x⁻¹)^10 := by
  rw [exp_neg]
  have hf : 0 < (Nat.factorial 10:ℝ) := by positivity
  have h := pow_div_factorial_le_exp x hx.le 10
  refine ((inv_le_inv₀ (exp_pos x) (by positivity)).mpr h).trans_eq ?_
  rw [inv_div,inv_pow,div_eq_mul_inv]

private theorem sieve_cost (hr : 0 < r) (h : E ≤ F*r^10) :
    4*E/(r^4/60) ≤ 240*F*r^6 := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

private theorem low_cost (K : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    (r^3)^2*roughCost K (r^3) (r^4/60) ≤ (2+60*K)*r^5 := by
  unfold roughCost
  have h : r^6 ≤ r^5 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hr'
      (by positivity : 0 ≤ r^5)
  have h' : (r^3)^2 * (2+K*r^3/(r^4/60)) = 2*r^6 + 60*K*r^5 := by
    field_simp
  rw [h']
  linarith only [h]

private theorem outer_cost (K b : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    roughCost K b (r^4/60) ≤ (2+60*K*b)/r^4 := by
  unfold roughCost
  rw [le_div_iff₀ (by positivity),add_mul]
  have h : K*b/(r^4/60)*r^4 = 60*K*b := by field_simp
  rw [h]
  linarith only [pow_le_one₀ hr.le hr' (n := 4)]

private def costConst (K b F : ℝ) :=
  9*b+6 + (2+60*K*b) * ((2+60*K)+2*b^2*(240*F*b+2))

private theorem selberg_decay (hK : 0 ≤ K) (hb : 0 < b) (hF : 0 ≤ F)
    (hr : 0 < r) (hr' : r ≤ 1) (hE : 0 ≤ E) (h : E ≤ F*r^10) :
    selbergCost K b (r^3) (r^4/60) (4*E/(r^4/60)) (r^6) ≤ costConst K b F * r := by
  have hd : r^4/60 ≤ r := by
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr' (n := 3)) hr.le
    linarith only [h₁,hr]
  have h₁ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 9*b+6)
  have h₂ : 4*E/(r^4/60)*b+2*r^6 ≤ (240*F*b+2)*r^5 := by
    refine (add_le_add (mul_le_mul_of_nonneg_right (sieve_cost hr h) hb.le) le_rfl).trans ?_
    have h₃ : r^6 ≤ r^5 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hr'
    exact le_trans (le_of_eq (by ring : 240*F*r^6*b+2*r^6 = (240*F*b+2)*r^6))
      (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have h₃ := add_le_add (low_cost K hr hr') (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*b^2))
  have h₄ := rough_cost_pos hK (by positivity : 0 ≤ r^3) (by positivity : 0 < r^4/60)
  refine (add_le_add h₁ (mul_le_mul (outer_cost K b hr hr') h₃ (by positivity)
    (by positivity))).trans_eq ?_
  unfold costConst
  field_simp

/-- Uniform cancellation in Selberg's identity, for an arbitrary fixed period. -/
theorem hasSelberg (hq : 0 < q) (C : ℝ) (ht : 0 < t) : HasSelberg q C t := by
  intro a b ε ha hab he
  obtain ⟨K,hK,hm⟩ := rough_prefix_bound
  obtain ⟨L₀,h₀,hw⟩ := harmonic_weights
  have hK' : 0 ≤ K := by linarith
  have hb := ha.trans hab
  let F := (Nat.factorial 10:ℝ)
  have hF : 0 ≤ F := by unfold F; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (max (L₀:ℝ) (max b⁻¹ (costConst K b F/ε)))
  obtain ⟨hL₀,hL⟩ := max_lt_iff.mp hL
  have h₀' : (1:ℝ) ≤ L₀ := by exact_mod_cast h₀
  have hL' := h₀'.trans_lt hL₀
  have hL'' : (0:ℝ) < L := by linarith
  obtain ⟨hbL,hεL⟩ := max_lt_iff.mp hL
  let r := (L:ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ hL'.le
  have hrb : r ≤ b := (inv_le_comm₀ hL'' hb).mpr hbL.le
  have hh : r^3 ≤ b := le_trans (by
    rw [pow_succ]
    exact mul_le_of_le_one_left hr.le (pow_le_one₀ hr.le hr')) hrb
  have hd : 0 < r^4/60 := by positivity
  have hdh : r^4/60 ≤ r^3 := by
    rw [pow_succ]
    have h := mul_le_of_le_one_right (by positivity : 0 ≤ r^3) hr'
    linarith only [h,hr,show 0 ≤ r^3 by positivity]
  have hd' := hdh.trans (pow_le_one₀ hr.le hr')
  have hs : (r^4/60) * (20*L : ℕ) ≤ r^3/3 := by
    push_cast
    unfold r
    field_simp
    norm_num
  have hw' := hw L (Nat.cast_le.mp hL₀.le) _ _ hd hs
  have hdec := selberg_decay hK' hb hF hr hr' (exp_pos (-(L:ℝ))).le (exp_cost hL'')
  have hdec' : costConst K b F * r ≤ ε := by
    rw [show r = (L:ℝ)⁻¹ by rfl,← div_eq_mul_inv,div_le_iff₀ hL'']
    exact ((div_lt_iff₀ he).mp hεL).le.trans_eq (mul_comm _ _)
  filter_upwards [selberg_cost_bound hq C ht (by positivity : 0 < r^6) hd hd' hdh hh
    hab.le hK' (by positivity) (by positivity) (fun y hy => hm _ y hd hy) hw'] with X h
  intro ξ hξ u hut hu
  exact (h ξ hξ u hut hu).trans (hdec.trans hdec')

end Erdos470.Elementary
end
end

/- ## HCancel -/
section
/-
# Prime and rough cancellation with arbitrary periodic multipliers

No character decomposition is required. The weighted prime estimate gives
a uniform bound for von Mangoldt sums. Inserting the exact identity
log n = ∑ d ∣ n, Λ(d) and dividing out the logarithm yields the rough result.
-/

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {X q : ℕ} {a b δ x y u K C t ε : ℝ} {ξ : ℕ → ℂ}

theorem logRough_bound (hc : BandControl X ε) (h : UniformWave q C t 0 b ε X)
    (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hm : (∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, rho ⌊(X:ℝ)^δ⌋₊ n / n) ≤ K)
    (hξ : Twist q ξ) (ht : t ≤ |u|) (hu : |u| ≤ (X:ℝ)^C)
    (hxy : x ≤ y) (hy : y ≤ b) :
    ‖logRough X ⌊(X:ℝ)^δ⌋₊ x y ξ u‖ ≤ K*(2*ε) := by
  have hs : Icc 1 ⌊(X:ℝ)^y⌋₊ ⊆ Icc 1 ⌊(X:ℝ)^b⌋₊ :=
    Icc_subset_Icc le_rfl (Nat.floor_mono (rpow_le_rpow_of_exponent_le hc.base.le hy))
  have hm' := (sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => div_nonneg (rho_nonneg ⌊(X:ℝ)^δ⌋₊ n) (Nat.cast_nonneg n))).trans hm
  rw [rough_single_identity hc.base]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm' (by positivity))
  rw [sum_mul]
  apply norm_sum_le_of_le
  intro d _
  rw [norm_mul,norm_mul,norm_signal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rho_nonneg _ _),← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sift_wave_cancel hc h he hd (hξ.scale d) ht hu
    (sub_le_sub hxy le_rfl) ((sub_le_self _ (logIndex_nonneg X d)).trans hy))
    (div_nonneg (rho_nonneg _ _) (Nat.cast_nonneg _))

/-- (12), uniform in the periodic multiplier and the endpoints. -/
theorem rough_cancellation (hq : 0 < q) (C : ℝ) (ht : 0 < t) (hd : 0 < δ)
    (ha : δ ≤ a) (hab : a ≤ b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖harmonic X ⌊(X:ℝ)^δ⌋₊ x y ξ u‖ ≤ ε := by
  obtain ⟨K,hK,hm⟩ := rough_prefix_bound
  have h₀ := hd.trans_le ha
  have hb := h₀.trans_le hab
  have hk := rough_cost_pos (by linarith : 0 ≤ K) hb.le hd
  let r := a*ε/(2*roughCost K b δ)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [band_control hr,wave_slope_zero hq ht (hasSelberg hq C ht) b r hb hr,
    hm _ _ hd (ha.trans hab)] with X hc h hm
  intro x y hx hxy hy ξ hξ u hut hu
  have hx' := h₀.trans_le hx
  have h₁ (s : ℝ) (hs : x ≤ s) (hs' : s ≤ y) :
      ‖logRough X ⌊(X:ℝ)^δ⌋₊ x s ξ u‖ ≤ roughCost K b δ * (2*r) :=
    logRough_bound hc h hr.le hd.le hm hξ hut hu hs (hs'.trans hy)
  refine (harmonic_abel hc.base hx' hxy (by positivity) h₁).trans ?_
  rw [div_le_iff₀ hx']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx he.le)
  unfold r
  field_simp
  exact le_rfl

theorem hasRoughCancellation (hq : 0 < q) (hd : 0 < δ) (ha : δ ≤ a)
    (hab : a ≤ b) (hξ : Twist q ξ) : HasRoughCancellation δ a b ξ := by
  intro t ε ht he
  filter_upwards [rough_cancellation hq 2 ht hd ha hab he] with X h
  intro u hut hu
  exact h a b le_rfl hab le_rfl ξ hξ u hut (by rwa [rpow_two])

theorem Transfer.periodicRoughCancellation : Transfer.PeriodicRoughCancellation := by
  intro q δ a b ξ hq hd ha hab _ hξ
  exact hasRoughCancellation hq hd ha hab.le hξ

end Erdos470.Elementary
end
end

open Filter Finset Real Erdos470.Elementary.Transfer

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2_H1_R1.H1]
  intro q δ a b ξ hq hd ha hab hb hξ hy
  exact periodicRoughCancellation hq hd ha hab hb ⟨hξ, hy⟩
