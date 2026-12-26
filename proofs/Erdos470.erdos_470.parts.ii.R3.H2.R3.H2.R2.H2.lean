import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2

/-!
# A bilinear estimate for quadratic tests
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

theorem conj_stdAddChar (x : ZMod N) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) :=
  (AddChar.map_neg_eq_conj _ _).symm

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

def divisorSum (R : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 R with d ∣ n, c d

def average (R : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 R, c d / d

def atDenom (R : ℕ) (c : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 R with r ∣ d, c d / d

def energy (R : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Icc 1 R, (r.totient:ℝ) * (atDenom R c r)^4

structure Majorant (R : ℕ) (c : ℕ → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ divisorSum R c n
  mass : (∑ d ∈ Icc 1 R, |c d|) ≤ R
  mean : average R c ≤ C
  fourth : energy R c ≤ C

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

theorem rho_at_scale (x : ℕ) {T : ℕ} (hX : 2 ≤ X) (ha : 0 < a)
    (hδ : a ≤ δ) (hT : (X:ℝ)^(4*a) ≤ T) :
    (∑ n ∈ Ioc x (x+T), rho ⌊(X:ℝ)^δ⌋₊ n) ≤ 4*T/(a*log (X:ℝ)) := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  let v := (X:ℝ)^a
  have h1 : 1 ≤ v := Real.one_le_rpow hx.le ha.le
  have h2 : ⌊v⌋₊ ≤ ⌊(X:ℝ)^δ⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le hδ)
  have h3 : ⌊v⌋₊^4 ≤ T := by
    have he : ((⌊v⌋₊:ℝ))^4 ≤ T := by
      apply (pow_le_pow_left₀ (by positivity) (Nat.floor_le (zero_le_one.trans h1)) 4).trans
      rw [mul_comm, ← Nat.cast_ofNat (n:=4) (R:=ℝ), Real.rpow_mul_natCast (by positivity)] at hT
      exact hT
    exact_mod_cast he
  apply (rho_upper x (Nat.floor_pos.mpr h1) h2 h3).trans
  have hp := Real.log_pos hx
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [← Real.log_rpow (by positivity)]
  exact Real.log_le_log (by positivity) (Nat.lt_floor_add_one v).le

end Erdos470.Elementary
end
end

/- ## RoughMass -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary

variable {n d m e z N : ℕ} {L : ℝ}

def sift (z N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (Rough z)

@[simp] theorem mem_sift : n ∈ sift z N ↔ 1 ≤ n ∧ n ≤ N ∧ Rough z n := by
  classical
  simp [sift,and_assoc]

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

lemma dvd_rad_iff (hp : primeSet P) (ht : primeSet T) :
    rad T ∣ rad P ↔ T ⊆ P := by
  refine ⟨fun h => ?_,rad_dvd⟩
  simpa only [factors hp,factors ht] using Nat.primeFactors_mono h (rad_pos hp).ne'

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

lemma encode_spec (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R)
    (ht : T ⊆ P) :
    atDenom R (encode P u) (rad T) = spec P u T := by
  have he := encode_twist hp hs hm (fun d => if rad T ∣ d then 1/(d:ℝ) else 0)
  refine Eq.trans ?_ (he.trans ?_)
  · simp [atDenom,sum_filter,mul_ite,div_eq_mul_inv]
  · apply sum_congr rfl
    intro S hS
    rw [prod_reci]
    simp [dvd_rad_iff (hp.sub (mem_powerset.mp hS)) (hp.sub ht),subcoef,ite_mul,mul_ite]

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

/- ## BrunEnergy -/
section
open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

variable {M R : ℕ}

def unitCost := (base ^ 4) ^ ⌈base ^ 4⌉₊
def energyConst := unitCost * ∑' r : ℕ, 1/(r:ℝ)^2

lemma unitCost_pos : 0 < unitCost :=
  pow_pos (pow_pos base_pos _) _

lemma energyConst_nonneg : 0 ≤ energyConst := mul_nonneg unitCost_pos.le (tsum_nonneg fun i => by positivity)

lemma card_cost (ht : primeSet T) :
    (base ^ T.card) ^ 4 ≤ unitCost * rad T := by
  let B := base ^ 4
  let S := T.filter (fun p : ℕ => (p:ℝ) ≤ B)
  have hS : S ⊆ T := filter_subset _ _
  have hB : 1 ≤ B := one_le_pow₀ base_ge
  have hs : S.card ≤ ⌈B⌉₊ := by
    have hin : S ⊆ Icc 1 ⌈B⌉₊ := by
      intro i hi
      exact mem_Icc.mpr ⟨(ht i (hS hi)).pos,
        Nat.cast_le.mp ((mem_filter.mp hi).2.trans (Nat.le_ceil B))⟩
    simpa using card_le_card hin
  have hu : (∏ p ∈ T \ S, B) ≤ ∏ p ∈ T, (p:ℝ) := by
    refine (prod_le_prod (s:=T \ S) (g:=fun p : ℕ => (p:ℝ))
      (fun _ _ => zero_le_one.trans hB) ?_).trans ?_
    · intro i hi
      exact le_of_not_ge (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
    · refine prod_le_prod_of_subset_of_one_le sdiff_subset (fun i _ => by positivity) ?_
      intro i hi _
      exact_mod_cast (ht i hi).pos
  have he : (base ^ T.card)^4 = (∏ p ∈ S, B) * (∏ p ∈ T \ S, B) := by
    rw [mul_comm,prod_sdiff hS,prod_const,← pow_mul, Nat.mul_comm,pow_mul]
  rw [he,prod_const,rad,Nat.cast_prod]
  exact mul_le_mul (pow_le_pow_right₀ hB hs) hu (prod_nonneg fun i _ => zero_le_one.trans hB)
    unitCost_pos.le

lemma spec_cost (hp : primeSet P) (hr : regular P u) (ht : T ⊆ P) :
    ((rad T).totient:ℝ) * (spec P u T)^4 ≤
      (unitCost * (mean P u)^4) * (1/(rad T:ℝ)^2) := by
  have ht' := hp.sub ht
  have hpos : (0:ℝ) < rad T := by exact_mod_cast rad_pos ht'
  have ha := pow_le_pow_left₀ (by positivity) (hr T ht) 4
  rw [mul_pow,mul_pow,Even.pow_abs (by decide : Even 4)] at ha
  have hb := ha.trans (mul_le_mul_of_nonneg_right (card_cost ht') (by positivity))
  have hc : ((rad T).totient:ℝ) ≤ rad T := by exact_mod_cast Nat.totient_le (rad T)
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (spec P u T)^4)).trans
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hb]

lemma encode_empty (hp : primeSet P) (hs : supported P u M)
    {r : ℕ} (hr : ¬r ∣ rad P) :
    atDenom R (encode P u) r = 0 := by
  apply sum_eq_zero
  intro d hd
  have he : encode P u d = 0 := by
    by_contra h
    exact hr ((mem_filter.mp hd).2.trans ((code_iff hp).mp (encode_support hp hs h).2))
  simp [he]

lemma encode_energy (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R) (hr : regular P u) :
    energy R (encode P u) ≤ energyConst * (mean P u)^4 := by
  have hU : 0 ≤ unitCost * (mean P u)^4 := mul_nonneg unitCost_pos.le (by positivity)
  calc
    _ ≤ ∑ r ∈ Icc 1 R, unitCost * (mean P u)^4 * (1/(r:ℝ)^2) := by
      refine sum_le_sum ?_
      intro r _
      by_cases h : r ∣ rad P
      · obtain ⟨T, hT, rfl⟩ := mem_image.mp ((code_iff hp).mpr h)
        rw [encode_spec hp hs hm (mem_powerset.mp hT)]
        exact spec_cost hp hr (mem_powerset.mp hT)
      · rw [encode_empty hp hs h,zero_pow (by decide : 4 ≠ 0),mul_zero]
        exact mul_nonneg hU (by positivity)
    _ ≤ _ := by
      rw [← mul_sum,energyConst,mul_right_comm unitCost (∑' r : ℕ, 1/(r:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left
        (Summable.sum_le_tsum _ (fun i _ => by positivity)
          (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))) hU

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

def scale (W : ℝ) (c : ℕ → ℝ) (d : ℕ) := W*c d

lemma scale_sum (W : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    divisorSum R (scale W c) n = W * divisorSum R c n := by
  simp [scale,divisorSum,mul_sum]

lemma scale_mean (W : ℝ) (c : ℕ → ℝ) :
    average R (scale W c) = W * average R c := by
  simp only [scale,average,mul_sum,← mul_div_assoc]

lemma scale_denom (W : ℝ) (c : ℕ → ℝ) (r : ℕ) :
    atDenom R (scale W c) r = W * atDenom R c r := by
  simp only [scale,atDenom,mul_sum,← mul_div_assoc]

lemma scale_energy (W : ℝ) (c : ℕ → ℝ) :
    energy R (scale W c) = W^4 * energy R c := by
  unfold energy
  rw [mul_sum]
  exact sum_congr rfl (fun r _ => by rw [scale_denom,mul_pow]; ring)

def cost (a : ℝ) := max 1 (max (8/a) (energyConst * (8/a)^4))

lemma Pack.major (b : Pack z.primesLE z L 1 u v) (hL : 1 ≤ L) (hz : 2 ≤ z)
    (hR : z^(20*L) ≤ R) (ha : 0 < a) (hW : 0 < W) (hs : W ≤ z)
    (hh : a*W ≤ log ((z:ℝ)+1)) :
    Majorant R (scale W (encode z.primesLE u)) (cost a) ∧
    ∀ n, W * rho z n ≤ divisorSum R (scale W (encode z.primesLE u)) n := by
  have hp := primeSet_primesLE z
  have hw := b.weights hz hL le_rfl hR
  have h₁ := pack_range hz hL hR
  have hm : z^(4*L+6) ≤ R := (Nat.le_mul_of_pos_right _ (by omega)).trans h₁
  have h₂ : W * mean z.primesLE u ≤ 8/a := by
    rw [le_div_iff₀ ha,show W * mean z.primesLE u * a = mean z.primesLE u * (a*W) by ring]
    exact (le_div_iff₀ (by positivity : 0 < a*W)).mp
      ((b.sup_bounds (by omega) le_rfl).1.trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hh))
  have h₃ : ∀ n, W * rho z n ≤ divisorSum R (scale W (encode z.primesLE u)) n := by
    intro n
    rw [scale_sum]
    exact mul_le_mul_of_nonneg_left (hw.upper n) hW.le
  refine ⟨⟨fun n => (mul_nonneg hW.le (rho_nonneg z n)).trans (h₃ n),?_,?_,?_⟩,h₃⟩
  · simp only [scale,abs_mul,abs_of_pos hW,← mul_sum]
    have hh' := encode_mass hp b.supU hm (by norm_num) b.sizeU
    rw [mul_one] at hh'
    rw [mul_comm]
    exact (mul_le_mul hh' hs hW.le (by positivity)).trans (by exact_mod_cast h₁)
  · rw [scale_mean,encode_mean hp b.supU hm]
    exact h₂.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [scale_energy]
    have hmu := hp.nonneg.trans (b.bracket.bounds hp).1
    apply (mul_le_mul_of_nonneg_left (encode_energy hp b.supU hm b.specU)
      (by positivity : 0 ≤ W^4)).trans
    rw [mul_left_comm,← mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hW.le hmu) h₂ 4)
      energyConst_nonneg).trans ((le_max_right _ _).trans (le_max_right _ _))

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

theorem hasMajorant {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∃ c, Majorant ⌊(X:ℝ)^κ⌋₊ c C ∧
      ∀ n, log (X:ℝ) * rho ⌊(X:ℝ)^δ⌋₊ n ≤ divisorSum ⌊(X:ℝ)^κ⌋₊ c n := by
  let L := ⌈40+16*exp 1⌉₊
  have hL : 40+16*exp 1 ≤ L := Nat.le_ceil _
  have hl : 1 ≤ L := by
    have hr : (1:ℝ) ≤ L := by linarith [exp_pos 1]
    exact_mod_cast hr
  let a := min δ (κ/((20*L:ℕ):ℝ))
  have ha : 0 < a := by unfold a; positivity
  have hs : a*((20*L:ℕ):ℝ) ≤ κ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨Brun.cost a,le_max_left _ _,?_⟩
  filter_upwards [eventually_log_floor ha,eventually_ge_atTop 2] with X hZ hX
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  obtain ⟨hz,hW⟩ := hZ
  have hR : ⌊(X:ℝ)^a⌋₊^(20*L) ≤ ⌊(X:ℝ)^κ⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^a)) _).trans
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hs
  obtain ⟨u,v,b⟩ := Brun.pack (by omega : 1 ≤ ⌊(X:ℝ)^a⌋₊) (le_refl (1:ℝ)) hL
  have hh : a*log (X:ℝ) ≤ log ((⌊(X:ℝ)^a⌋₊:ℝ)+1) := by
    rw [← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) (Nat.lt_floor_add_one _).le
  have hpos := Real.log_pos hx
  obtain ⟨hm,hs'⟩ := b.major hl hz hR ha hpos hW hh
  have hz' : ⌊(X:ℝ)^a⌋₊ ≤ ⌊(X:ℝ)^δ⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le (min_le_left _ _))
  exact ⟨_,hm,fun n => (mul_le_mul_of_nonneg_left (rho_mono hz' n) hpos.le).trans (hs' n)⟩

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

def multilinear (z N k : ℕ) (F : ℕ → ℂ) :=
  ∑ v ∈ tapes z N (Fin k), F (∏ i, v i)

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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset (ι → ℕ)}

def multiplicity (K : ℕ) := (2^K:ℕ)^K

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

lemma pow_cast {x y : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ y)^n = x^(y*n) := (Real.rpow_mul_natCast hx y n).symm

lemma floor_pow_lower (hX : 1 < (X:ℝ)) (hk : 1 ≤ K) (hδ : (K:ℝ)*δ = 2) :
    X^2 < (⌊(X:ℝ)^δ⌋₊+1)^K := by
  have he : ((X:ℝ)^δ)^K = (X:ℝ)^2 := by
    rw [pow_cast (by positivity),mul_comm δ,hδ]
    norm_num
  have ht := pow_lt_pow_left₀ (Nat.lt_floor_add_one ((X:ℝ)^δ)) (by positivity) (by omega : K ≠ 0)
  rw [he] at ht
  exact_mod_cast ht

variable {L D P : ℕ} {A : ℝ}

end Transfer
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

def gap (x : ℝ) := |x - round x|

theorem gap_nonneg (x : ℝ) : 0 ≤ gap x := abs_nonneg _

theorem gap_le_half (x : ℝ) : gap x ≤ 1/2 := abs_sub_round x

theorem gap_le (x : ℝ) (m : ℤ) : gap x ≤ |x - (m:ℝ)| := round_le x m

theorem phase_int (m : ℤ) : phase m = 1 := by
  rw [phase, Complex.ofReal_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem gap_chord (x : ℝ) : 4 * gap x ≤ ‖phase x - 1‖ := by
  have h := le_norm_phase_sub_one (abs_sub_round x)
  simpa only [gap, phase_sub, phase_int, map_one, mul_one] using h

theorem geom_interval (m n : ℕ) (x : ℝ) :
    ‖∑ i ∈ Ico m n, phase ((i:ℝ)*x)‖ * (2 * gap x) ≤ 1 := by
  by_cases hmn : m ≤ n
  · have he : (∑ i ∈ Ico m n, phase ((i:ℝ)*x)) * (phase x - 1) =
        phase ((n:ℝ)*x) - phase ((m:ℝ)*x) := by
      rw [sum_mul]
      refine Eq.trans ?_ (sum_Ico_sub (fun i : ℕ => phase ((i:ℝ)*x)) hmn)
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, phase_add, mul_sub, mul_one]
    have h := norm_sub_le (phase ((n:ℝ)*x)) (phase ((m:ℝ)*x))
    rw [norm_phase, norm_phase, ← he, norm_mul] at h
    have hc := (mul_le_mul_of_nonneg_left (gap_chord x)
      (norm_nonneg (∑ i ∈ Ico m n, phase ((i:ℝ)*x)))).trans h
    linarith
  · simp [Ico_eq_empty_of_le (le_of_not_ge hmn)]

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

/-- Count separated points lying near the integer lattice. -/
theorem near_integer_count {ι : Type} [LinearOrder ι] {s : Finset ι} {L R d r : ℝ}
    {f : ι → ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hLR : L ≤ R)
    (hf : ∀ i ∈ s, L ≤ f i ∧ f i ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + d ≤ f j)
    (hgap : ∀ i ∈ s, gap (f i) ≤ r) :
    (s.card:ℝ) ≤ (R-L+2) * (1 + 2*r/d) := by
  classical
  let m (i : ι) := round (f i)
  let t := s.image m
  have hcard : (t.card:ℝ) ≤ R-L+2 := by
    have ht (z : ℤ) (hz : z ∈ t) : L-1/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ R+1/2 := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have h := hf i hi
      have h' := abs_le.mp (abs_sub_round (f i))
      unfold m
      constructor <;> linarith
    have h := separated_count (f := fun z : ℤ => (z:ℝ)) (d := 1)
      (by norm_num) (by linarith : L-1/2 ≤ R+1/2) ht
      (fun i _ j _ hij => by exact_mod_cast (by omega : i+1 ≤ j))
    linarith
  have hfib (z : ℤ) : ((s.filter fun i => m i = z).card:ℝ) ≤ 1 + 2*r/d := by
    let w := s.filter (fun i => m i = z)
    have hw (i : ι) (hi : i ∈ w) : (z:ℝ)-r ≤ f i ∧ f i ≤ (z:ℝ)+r := by
      obtain ⟨hi',rfl⟩ := mem_filter.mp hi
      have h := abs_le.mp (hgap i hi')
      unfold m
      constructor <;> linarith
    have h := separated_count hd (by linarith : (z:ℝ)-r ≤ (z:ℝ)+r) hw
      (fun i hi j hj => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
    rwa [show (z:ℝ)+r-(z-r) = 2*r by ring] at h
  rw [card_eq_sum_card_fiberwise (f := m) (t := t) (fun i hi => mem_image_of_mem m hi),
    Nat.cast_sum]
  apply (sum_le_card_nsmul _ _ _ (fun z _ => hfib z)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

variable {A B : ℕ} {T θ : ℝ} {s : Finset ℕ}

private lemma close_pair (hT : 1 ≤ T) (hA : 2*T ≤ A)
    (hs : s ⊆ Icc 1 A) (hcard : (A:ℝ)/T < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ (j:ℝ) - i ≤ 2*T := by
  by_contra! h
  have h₀ : 0 < T := by linarith
  have hc := separated_count (s := s) (f := fun i : ℕ => (i:ℝ))
    (by positivity : 0 < 2*T) (Nat.cast_nonneg A)
    (fun i hi => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (mem_Icc.mp (hs hi)).2⟩)
    (fun i hi j hj hij => by linarith [h i hi j hj hij])
  have hle : 1 + ((A:ℝ)-0)/(2*T) ≤ A/T := by
    field_simp
    linarith
  exact hcard.not_ge (hc.trans hle)

private lemma gap_neg_le (x : ℝ) : gap (-x) ≤ gap x := by
  apply (gap_le _ (-round x)).trans_eq
  rw [Int.cast_neg, show -x - -(round x:ℝ) = -(x - round x) by ring, abs_neg]
  rfl

private lemma multiply_hits {q : ℕ} {h : ℤ} {a : ℕ}
    (hq : (q:ℝ) ≤ 2*T) (ha : gap (a*θ) ≤ T/B) :
    gap (a*|(q:ℝ)*θ-h|) ≤ 2*T^2/B := by
  have ht : 0 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have h₀ : gap (a*((q:ℝ)*θ-h)) ≤ 2*T^2/B := by
    apply (gap_le _ ((q:ℤ)*round (a*θ) - a*h)).trans
    push_cast
    rw [show (a:ℝ)*(q*θ-h)-(q*(round (a*θ):ℝ)-a*h) = q*(a*θ-round (a*θ)) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    apply (mul_le_mul hq ha (gap_nonneg _) (by positivity)).trans_eq
    ring
  rcases le_total 0 ((q:ℝ)*θ-h) with hpos | hneg
  · rwa [abs_of_nonneg hpos]
  · rw [abs_of_nonpos hneg, mul_neg]
    exact (gap_neg_le _).trans h₀

private lemma sharpen_count {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : ρ ≤ Δ)
    (ht : 0 < T) (ha : 0 < (A:ℝ)) (hb : 0 < (B:ℝ)) (hB : 12*T^3 ≤ B)
    (he : Δ = 2*T^2/B)
    (h : (A:ℝ)/T < (A*ρ+2)*(1+2*Δ/ρ)) :
    ρ ≤ 24*T^3/((A:ℝ)*B) := by
  have hc : (A*ρ+2)*(1+2*Δ/ρ) ≤ 3*A*Δ+6*Δ/ρ := by
    have hstep : 1+2*Δ/ρ ≤ 3*Δ/ρ := by field_simp; linarith
    apply (mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (A:ℝ)*ρ+2)).trans_eq
    field_simp
    ring
  have hsmall : 3*A*Δ ≤ A/(2*T) := by
    rw [he]
    field_simp
    linarith
  have hlarge : A/(2*T) < 6*Δ/ρ := by
    linarith only [h.trans_le hc, hsmall, show (A:ℝ)/T = 2*(A/(2*T)) by ring]
  rw [he] at hlarge
  field_simp at hlarge ⊢
  linarith

/-- A dense set of hits forces a rational approximation with denominator
at most 2T and error controlled by the area of the rectangle. -/
theorem dense_hits (hT : 1 ≤ T) (hA : 2*T ≤ A) (hB : 12*T^3 ≤ B)
    (hs : s ⊆ Icc 1 A) (hcard : (A:ℝ)/T < s.card)
    (hh : ∀ a ∈ s, gap (a*θ) ≤ T/B) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 2*T ∧ ∃ h : ℤ, |(q:ℝ)*θ-h| ≤ 24*T^3/((A:ℝ)*B) := by
  have ht : 0 < T := by linarith
  have ha : 0 < (A:ℝ) := by linarith
  have hb : 0 < (B:ℝ) := lt_of_lt_of_le (by positivity) hB
  obtain ⟨i,hi,j,hj,hij,hsmall⟩ := close_pair hT hA hs hcard
  let q := j-i
  let h := round (j*θ) - round (i*θ)
  have hq : (q:ℝ) ≤ 2*T := by rwa [show (q:ℝ) = (j:ℝ)-i from Nat.cast_sub hij.le]
  refine ⟨q,by unfold q; omega,hq,h,?_⟩
  let ρ := |(q:ℝ)*θ-h|
  let Δ := 2*T^2/B
  have he : ρ ≤ 2*T/B := by
    dsimp [ρ, q, h]
    rw [Nat.cast_sub hij.le, Int.cast_sub, sub_mul, sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    exact (add_le_add (hh j hj) (hh i hi)).trans_eq (by ring)
  have hΔ : ρ ≤ Δ := by
    apply he.trans
    exact div_le_div_of_nonneg_right (by nlinarith) hb.le
  rcases (abs_nonneg ((q:ℝ)*θ-h)).eq_or_lt with hz | hρ
  · rw [← hz]
    positivity
  have hc : (s.card:ℝ) ≤ (A*ρ+2)*(1+2*Δ/ρ) := by
    have hs₀ (a : ℕ) (hu : a ∈ s) : 0 ≤ a*ρ ∧ a*ρ ≤ A*ρ := by
      exact ⟨mul_nonneg (Nat.cast_nonneg a) hρ.le,
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp (hs hu)).2) hρ.le⟩
    have hsep (i j : ℕ) (hij : i < j) : i*ρ+ρ ≤ j*ρ := by
      have hl : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      have hstep := mul_le_mul_of_nonneg_right hl hρ.le
      simpa only [add_mul, one_mul] using hstep
    have hcount := near_integer_count (f := fun a : ℕ => a*ρ) (r := Δ) hρ
      (hρ.le.trans hΔ) (mul_nonneg ha.le hρ.le) hs₀
      (fun i _ j _ => hsep i j) (fun a hu => multiply_hits (h := h) hq (hh a hu))
    rwa [sub_zero] at hcount
  exact sharpen_count hρ hΔ ht ha hb hB rfl (hcard.trans_le hc)

end PrimeReduction.Cyclic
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

def corr (f p : ZMod N → ℂ) (u : ZMod N) : ℂ :=
  (N:ℂ)⁻¹ * ∑ t : ZMod N, f t * conj (p (t+u))

private lemma conj_inv (p : ZMod N → ℂ) (t u : ZMod N) :
    conj (p (t+u)) = ∑ k : ZMod N,
      ZMod.stdAddChar (-(t*k)) * conj (hat p k) * ZMod.stdAddChar (-(k*u)) := by
  rw [inversion p (t+u), map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, conj_stdAddChar, mul_add, mul_comm k t, neg_add, AddChar.map_add_eq_mul]
  ring

theorem corr_eq (f p : ZMod N → ℂ) (u : ZMod N) :
    corr f p u = ∑ k : ZMod N, hat f k * conj (hat p k) * ZMod.stdAddChar (-(k*u)) := by
  rw [corr]
  simp only [conj_inv, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [hat_apply f]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  ring

private lemma ofReal_sq (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem parseval (f : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖hat f k‖^2 = (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖f t‖^2 := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum, ofReal_sq, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  simpa only [corr, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, add_zero] using
    (corr_eq f f 0).symm

private lemma dft_energy (f : ZMod N → ℂ) :
    (N:ℝ)⁻¹ * ∑ k : ZMod N, ‖ZMod.dft f k‖^2 = ∑ t : ZMod N, ‖f t‖^2 := by
  have h := parseval f
  simp only [hat, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum] at h
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  apply mul_left_cancel₀ (inv_ne_zero hn)
  rw [← mul_assoc, ← sq]
  exact h

/-- Plancherel for the correlation function on all shifts. -/
theorem corr_energy (f p : ZMod N → ℂ) :
    (N:ℝ)⁻¹ * ∑ u : ZMod N, ‖corr f p u‖^2 =
      ∑ k : ZMod N, ‖hat f k‖^2 * ‖hat p k‖^2 := by
  let C (k : ZMod N) := hat f k * conj (hat p k)
  have he (u : ZMod N) : corr f p u = ZMod.dft C u := by
    rw [corr_eq, ZMod.dft_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _
  simp only [he, dft_energy, C, norm_mul, Complex.norm_conj, mul_pow]

/-- An operator norm bound uniform in the input f. -/
theorem corr_energy_le (f : ZMod N → ℂ) {p : ZMod N → ℂ} {E : ℝ}
    (hp : ∀ k, ‖hat p k‖ ≤ E) :
    ∑ u : ZMod N, ‖corr f p u‖^2 ≤ E^2 * ∑ t : ZMod N, ‖f t‖^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hn)
  rw [corr_energy, mul_left_comm, ← parseval, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hp k) 2)
    (sq_nonneg _)

/-- Fourier expansion of a self-correlation. -/
theorem autocorr_eq (f : ZMod N → ℂ) (u : ZMod N) :
    corr f f u = ∑ k : ZMod N, (↑(‖hat f k‖^2) : ℂ) * ZMod.stdAddChar (-(k*u)) := by
  simp only [corr_eq, ofReal_sq]

/- ## Discrete differences -/

theorem hat_shift (f : ZMod N → ℂ) (u k : ZMod N) :
    hat (fun t => f (t+u)) k = ZMod.stdAddChar (u*k) * hat f k := by
  rw [hat_apply, hat_apply, mul_left_comm (ZMod.stdAddChar _)]
  congr 1
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro t
  change ZMod.stdAddChar (-(t*k)) * f (t+u) = ZMod.stdAddChar (u*k) *
    (ZMod.stdAddChar (-((t+u)*k)) * f (t+u))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, show u*k + -((t+u)*k) = -(t*k) by ring]

def diff (f : ZMod N → ℂ) (t : ZMod N) := f (t+1) - f t

theorem hat_diff (f : ZMod N → ℂ) (k : ZMod N) :
    hat (diff f) k = (ZMod.stdAddChar k - 1) * hat f k := by
  have he : diff f = (fun t => f (t+1)) - f := rfl
  have hh : hat (diff f) k = hat (fun t => f (t+1)) k - hat f k := by
    simp only [he, hat, map_sub, Pi.sub_apply, mul_sub]
  rw [hh, hat_shift, one_mul, sub_mul, one_mul]

theorem diff_energy (f : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖ZMod.stdAddChar k - 1‖^2 * ‖hat f k‖^2 =
    (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖diff f t‖^2 := by
  simpa only [hat_diff, norm_mul, mul_pow] using parseval (diff f)

theorem norm_hat_le (f : ZMod N → ℂ) (k : ZMod N) :
    ‖hat f k‖ ≤ (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖f t‖ := by
  rw [hat_apply, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul, norm_stdAddChar, one_mul])

theorem variation_bound (f : ZMod N → ℂ) (k : ZMod N) :
    ‖ZMod.stdAddChar k - 1‖ * ‖hat f k‖ ≤ (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖diff f t‖ := by
  simpa only [hat_diff, norm_mul] using norm_hat_le (diff f) k

/-- A tail estimate on any set of frequencies away from zero, measured
using chord distance on the unit circle. -/
theorem tail_energy (f : ZMod N → ℂ) (S : Finset (ZMod N)) {r : ℝ}
    (hr : 0 ≤ r) (hS : ∀ k ∈ S, r ≤ ‖ZMod.stdAddChar k - 1‖) :
    r^2 * (∑ k ∈ S, ‖hat f k‖^2) ≤
      (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖diff f t‖^2 := by
  rw [← diff_energy, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (hS k hk) 2) (sq_nonneg _)

end PrimeReduction.Cyclic
end
end

/- ## RowModulation -/
section
/-
# Row-dependent phase corrections

A finite matrix estimate uniform in bounded column coefficients tolerates
a small, different frequency perturbation in each row. Each binary digit
of the column label contributes one separable correction.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Cyclic

variable {α β : Type} [Fintype α] [Fintype β]

/-- An upper bound on the output energy for every bounded column vector. -/
def MatrixBound (W : α → β → ℂ) (E : ℝ) : Prop :=
  ∀ b : β → ℂ, (∀ t, ‖b t‖ ≤ 1) →
    (∑ u : α, ‖∑ t : β, W u t * b t‖^2) ≤ E

variable {W : α → β → ℂ} {E c : ℝ}

theorem MatrixBound.nonneg (h : MatrixBound W E) : 0 ≤ E := by
  simpa using h (fun _ => 0) (by simp)

private lemma norm_add_mul_sq (x y z : ℂ) (hc : 0 ≤ c) (hz : ‖z‖ ≤ c) :
    ‖x + z*y‖^2 ≤ (1+c) * (‖x‖^2 + c * ‖y‖^2) := by
  have h : ‖x + z*y‖ ≤ ‖x‖ + c * ‖y‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) _
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith [mul_nonneg hc (sq_nonneg (‖x‖ - ‖y‖))]

/-- A separable perturbation uses the same initial estimate twice. -/
theorem MatrixBound.mask (h : MatrixBound W E) (hc : 0 ≤ c)
    {z : α → ℂ} {v : β → ℂ} (hz : ∀ u, ‖z u‖ ≤ c) (hv : ∀ t, ‖v t‖ ≤ 1) :
    MatrixBound (fun u t => W u t * (1 + z u * v t)) ((1+c)^2 * E) := by
  intro b hb
  let x (u : α) := ∑ t : β, W u t * b t
  let y (u : α) := ∑ t : β, W u t * (v t * b t)
  have hx : ∑ u : α, ‖x u‖^2 ≤ E := h b hb
  have hy : ∑ u : α, ‖y u‖^2 ≤ E := by
    apply h (fun t => v t * b t)
    intro t
    rw [norm_mul]
    exact mul_le_one₀ (hv _) (norm_nonneg _) (hb _)
  have he (u : α) : (∑ t : β, W u t * (1 + z u * v t) * b t) = x u + z u * y u := by
    unfold x y
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    ring
  simp only [he]
  calc
    _ ≤ ∑ u : α, (1+c) * (‖x u‖^2 + c * ‖y u‖^2) :=
      sum_le_sum fun u _ => norm_add_mul_sq _ _ _ hc (hz u)
    _ ≤ (1+c) * (E + c * E) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hx (mul_le_mul_of_nonneg_left hy hc)) (by positivity)
    _ = _ := by ring

private lemma peel_bit (t : ℕ) (x : ℝ) :
    phase (x * t) = phase ((2*x) * (↑(t/2) : ℝ)) *
      (1 + (phase x - 1) * (if t % 2 = 0 then 0 else 1)) := by
  by_cases h : t % 2 = 0
  · have ht : (t:ℝ) = 2 * (↑(t/2) : ℝ) := by exact_mod_cast (by omega : t = 2*(t/2))
    rw [if_pos h, mul_zero, add_zero, mul_one, ht]
    congr 1
    ring
  · have ht : (t:ℝ) = 2 * (↑(t/2) : ℝ) + 1 :=
      by exact_mod_cast (by omega : t = 2*(t/2)+1)
    rw [if_neg h, mul_one, add_sub_cancel, ← phase_add, ht]
    congr 1
    ring

/-- A bound indexed by the bit length of the largest column label. -/
theorem MatrixBound.phase_bits (h : MatrixBound W E) {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {d : β → ℕ} (hd : ∀ t, d t < 2^k) {δ : α → ℝ} (hδ : ∀ u, |δ u| ≤ r) :
    MatrixBound (fun u t => W u t * phase (δ u * d t))
      (Real.exp (4*Real.pi*r*((2:ℝ)^k-1)) * E) := by
  induction k generalizing r d δ with
  | zero =>
    have he (t : β) : d t = 0 := by simpa using hd t
    simpa only [he, Nat.cast_zero, mul_zero, phase_zero, mul_one, pow_zero,
      sub_self, Real.exp_zero, one_mul] using h
  | succ k ih =>
    have hd' : ∀ t, d t / 2 < 2^k := by
      intro t
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact hd t
    have hδ' : ∀ u, |2 * δ u| ≤ 2*r := by
      intro u
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (hδ _) (by norm_num)
    let z (u : α) := phase (δ u) - 1
    let v (t : β) : ℂ := if d t % 2 = 0 then 0 else 1
    have hz (u : α) : ‖z u‖ ≤ 2 * Real.pi * r :=
      (norm_phase_sub_one_le _).trans (mul_le_mul_of_nonneg_left (hδ _) (by positivity))
    have hv (t : β) : ‖v t‖ ≤ 1 := by unfold v; split <;> simp
    have h₀ := ih (r := 2*r) (d := fun t => d t/2) (δ := fun u => 2*δ u)
      (by positivity) hd' hδ'
    have h₁ := h₀.mask (z := z) (v := v) (by positivity) hz hv
    intro b hb
    have hform (u : α) (t : β) : W u t * phase (δ u * d t) =
        W u t * phase ((2*δ u) * (↑(d t / 2) : ℝ)) * (1 + z u * v t) := by
      rw [peel_bit, ← mul_assoc]
    simp only [hform]
    apply (h₁ b hb).trans
    have he : 1 + 2 * Real.pi * r ≤ Real.exp (2 * Real.pi * r) :=
      by rw [add_comm]; exact Real.add_one_le_exp _
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h.nonneg
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
      (Real.exp_pos _).le).trans_eq
    rw [sq, ← Real.exp_add, ← Real.exp_add, pow_succ]
    congr 1
    ring

variable {N : ℕ} [NeZero N]

/-- Perturbing each row's Fourier frequency by at most half a grid step
increases the energy by at most exp(4π), uniformly in the group size. -/
theorem MatrixBound.rounded {W : α → ZMod N → ℂ} (h : MatrixBound W E)
    {δ : α → ℝ} (hδ : ∀ u, |δ u| ≤ 1/2) :
    MatrixBound (fun u t => W u t * phase (-δ u / N * t.val)) (Real.exp (4*Real.pi) * E) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hbits (t : ZMod N) : t.val < 2^(Nat.log 2 N).succ :=
    t.val_lt.trans (Nat.lt_pow_succ_log_self (by decide) N)
  have hδ' (u : α) : |-δ u / N| ≤ (1/2:ℝ)/N := by
    rw [abs_div, abs_neg, abs_of_pos hn]
    exact div_le_div_of_nonneg_right (hδ u) hn.le
  have hm := h.phase_bits (k := (Nat.log 2 N).succ) (r := (1/2:ℝ)/N)
    (d := ZMod.val) (δ := fun u => -δ u / N) (by positivity) hbits hδ'
  intro b hb
  apply (hm b hb).trans
  apply mul_le_mul_of_nonneg_right _ h.nonneg
  apply Real.exp_le_exp.mpr
  have hp : (2:ℝ)^(Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne N)
  rw [pow_succ, mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  linarith

/-- A correlation kernel, including the normalization of the mean. -/
def corrMatrix (p : ZMod N → ℂ) (u t : ZMod N) :=
  (N:ℂ)⁻¹ * (p t * conj (p (t+u)))

theorem corr_matrix_bound {p : ZMod N → ℂ} (hp : ∀ k, ‖hat p k‖ ≤ E) :
    MatrixBound (corrMatrix p) (E^2 * ∑ t : ZMod N, ‖p t‖^2) := by
  intro b hb
  have he (u : ZMod N) :
      (∑ t : ZMod N, corrMatrix p u t * b t) = corr (fun t => p t * b t) p u := by
    rw [corr, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    unfold corrMatrix
    ring
  simp only [he]
  apply (corr_energy_le _ hp).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb _)

/-- The integer i is fixed across rows. The fractional parts δ can vary. -/
def roundedCorr (p : ZMod N → ℂ) (δ : ZMod N → ℝ) (i : ℤ) (u : ZMod N) :=
  (N:ℂ)⁻¹ * ∑ t : ZMod N,
    p t * conj (p (t+u)) * phase (-((i:ℝ) + δ u) * t.val / N)

theorem rounded_corr_energy {p : ZMod N → ℂ} (hp : ∀ k, ‖hat p k‖ ≤ E)
    {δ : ZMod N → ℝ} (hδ : ∀ u, |δ u| ≤ 1/2) (i : ℤ) :
    ∑ u : ZMod N, ‖roundedCorr p δ i u‖^2 ≤
      Real.exp (4*Real.pi) * (E^2 * ∑ t : ZMod N, ‖p t‖^2) := by
  let b (t : ZMod N) := phase (-(i:ℝ) * t.val / N)
  have hb (t : ZMod N) : ‖b t‖ ≤ 1 := (norm_phase _).le
  have hm := (corr_matrix_bound hp).rounded hδ b hb
  apply le_trans (le_of_eq ?_) hm
  refine sum_congr rfl fun u _ => ?_
  congr 2
  rw [roundedCorr, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  dsimp only [corrMatrix,b]
  rw [mul_assoc _ _ (phase (-(i:ℝ) * t.val / N)),
    ← phase_add, ← mul_assoc]
  congr 2
  ring

/- ## Cyclic correlations along rounded lines -/

/-- Multiply by the quadratic phase with coefficient x/2. -/
def chirp (x : ℝ) (f : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  f t * phase (x * (t.val:ℝ)^2 / 2)

/-- The multiplicative derivative, with conjugation on the shifted factor. -/
def pair (f : ZMod N → ℂ) (u t : ZMod N) : ℂ := f t * conj (f (t+u))

@[simp] theorem norm_chirp (x : ℝ) (f : ZMod N → ℂ) (t : ZMod N) :
    ‖chirp x f t‖ = ‖f t‖ := by simp [chirp]

theorem char_neg_mul (t : ZMod N) (k : ℤ) :
    ZMod.stdAddChar (-(t*(k:ZMod N))) = phase (-(t.val:ℝ)*(k:ℝ)/N) := by
  have he := stdAddChar_int N (-(t.val:ℤ)*k)
  push_cast at he
  rwa [ZMod.natCast_zmod_val, neg_mul] at he

private lemma chirp_quotient (x : ℝ) (f : ZMod N → ℂ) (u t : ZMod N)
    (h : f t ≠ 0 → t.val + u.val < N) :
    chirp x f t * conj (chirp x f (t+u)) =
      pair f u t * phase (-x * u.val * t.val - x * (u.val:ℝ)^2 / 2) := by
  by_cases hzero : f t = 0
  · simp [chirp, pair, hzero]
  rw [chirp, chirp, map_mul, mul_mul_mul_comm, ← phase_sub, ZMod.val_add_of_lt (h hzero), pair]
  congr 2
  push_cast
  ring

/-- Exact phase identity on one row, assuming no wraparound on the support. -/
theorem rounded_chirp_eq (x : ℝ) (f : ZMod N → ℂ) (u : ZMod N)
    (h : ∀ t, f t ≠ 0 → t.val + u.val < N) (d i : ℤ)
    {δ : ZMod N → ℝ} (hδ : δ u = (d:ℝ) - x*N*u.val) :
    hat (pair f u) ((d+i:ℤ):ZMod N) =
      phase (x * (u.val:ℝ)^2 / 2) * roundedCorr (chirp x f) δ i u := by
  rw [hat_apply, roundedCorr, mul_left_comm (phase _)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [char_neg_mul, chirp_quotient x f u t (h t), hδ]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hphase : -(t.val:ℝ)*((d+i:ℤ):ℝ)/N =
      x * (u.val:ℝ)^2 / 2 +
      ((-x * u.val * t.val - x * (u.val:ℝ)^2 / 2) +
        (-((i:ℝ)+((d:ℝ)-x*N*u.val)) * t.val / N)) := by
    push_cast
    field_simp
    ring
  rw [hphase, phase_add, phase_add]
  ring

/-- Along one rounded frequency line, energy is controlled by the largest
Fourier coefficient after removing the corresponding quadratic phase. -/
theorem rounded_strip (x : ℝ) (f : ZMod N → ℂ) (S : Finset (ZMod N))
    (h : ∀ u ∈ S, ∀ t, f t ≠ 0 → t.val + u.val < N)
    (d : ZMod N → ℤ) (hd : ∀ u ∈ S, |(d u:ℝ) - x*N*u.val| ≤ 1/2)
    (i : ℤ) (hp : ∀ k, ‖hat (chirp x f) k‖ ≤ E) :
    (∑ u ∈ S, ‖hat (pair f u) ((d u+i:ℤ):ZMod N)‖^2) ≤
      Real.exp (4*Real.pi) * (E^2 * ∑ t : ZMod N, ‖f t‖^2) := by
  let δ (u : ZMod N) := if u ∈ S then (d u:ℝ) - x*N*u.val else 0
  have hδ (u : ZMod N) : |δ u| ≤ 1/2 := by
    unfold δ
    split
    · exact hd _ (by assumption)
    · norm_num
  have he := rounded_corr_energy hp hδ i
  simp only [norm_chirp] at he
  apply le_trans _ he
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun u hu => le_of_eq ?_
  rw [rounded_chirp_eq x f u (h u hu) (d u) i (δ := δ) (if_pos hu), norm_mul,
    norm_phase, one_mul]

end PrimeReduction.Cyclic
end
end

/- ## SpectralBound -/
section
/-
# Energy on the exceptional frequency strips

The first bound works for any major-frequency cover by finitely many
rounded lines. The application constructs such a cover using the
small-denominator alternative for the rectangular exponential kernel.
-/

open Finset
noncomputable section
namespace PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {f : ZMod N → ℂ} {U K : Finset (ZMod N)}
    {F E D : ℝ}

/-- On these rows the support of f never meets a cyclic wrap. -/
def NoWrap (f : ZMod N → ℂ) (U : Finset (ZMod N)) : Prop :=
  ∀ u ∈ U, ∀ t, f t ≠ 0 → t.val + u.val < N

def mass (f : ZMod N → ℂ) (u k : ZMod N) := ‖hat (pair f u) k‖^2

theorem mass_nonneg (f : ZMod N → ℂ) (u k : ZMod N) : 0 ≤ mass f u k := sq_nonneg _

theorem mass_le (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (u : ZMod N) (K : Finset (ZMod N)) :
    (∑ k ∈ K, mass f u k) ≤ F^4 := by
  have he (t : ZMod N) : ‖pair f u t‖^2 ≤ F^4 := by
    rw [pair, norm_mul, Complex.norm_conj, show (4:ℕ) = 2*2 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by rw [sq]; exact mul_le_mul (hf _) (hf _) (norm_nonneg _) hF) _
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ K)
    (fun k _ _ => mass_nonneg f u k))
  unfold mass
  rw [parseval]
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ (fun t _ => he t))
    (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq
  rw [card_univ, ZMod.card, nsmul_eq_mul, inv_mul_cancel_left₀]
  exact_mod_cast NeZero.ne N

/-- The rounded frequency on the line x, plus a fixed integer offset i. -/
def line (x : ℝ) (i : ℤ) (u : ZMod N) : ZMod N :=
  ((round (x*N*u.val) + i : ℤ) : ZMod N)

def stripEnergy (E : ℝ) (f : ZMod N → ℂ) :=
  Real.exp (4*Real.pi) * (E^2 * ∑ t : ZMod N, ‖f t‖^2)

variable {ι : Type} {R : Finset ι} {I : Finset ℤ} {x : ι → ℝ}

theorem cover_energy (hwrap : NoWrap f U)
    (hp : ∀ r ∈ R, ∀ k, ‖hat (chirp (x r) f) k‖ ≤ E)
    (S : ZMod N → Finset (ZMod N))
    (hs : ∀ u ∈ U, ∀ k ∈ S u, ∃ r ∈ R, ∃ i ∈ I, k = line (x r) i u) :
    (∑ u ∈ U, ∑ k ∈ S u, mass f u k) ≤
    (R.card:ℝ) * I.card * stripEnergy E f := by
  let P := R ×ˢ I
  let k₀ (u : ZMod N) (p : ι × ℤ) := line (x p.1) p.2 u
  have hc (u : ZMod N) (hu : u ∈ U) : S u ⊆ P.image (k₀ u) := by
    intro k hk
    obtain ⟨r,hr,i,hi,he⟩ := hs u hu k hk
    exact mem_image.mpr ⟨(r,i),mem_product.mpr ⟨hr,hi⟩,he.symm⟩
  have he (p : ι × ℤ) (hp' : p ∈ P) :
      (∑ u ∈ U, mass f u (k₀ u p)) ≤ stripEnergy E f := by
    apply rounded_strip (x p.1) f U hwrap (fun u => round (x p.1 * N * u.val))
      _ p.2 (hp p.1 (mem_product.mp hp').1)
    intro u _
    rw [abs_sub_comm]
    exact abs_sub_round _
  calc
    _ ≤ ∑ u ∈ U, ∑ p ∈ P, mass f u (k₀ u p) := by
      refine sum_le_sum fun u hu => ?_
      exact (sum_le_sum_of_subset_of_nonneg (hc u hu) (fun k _ _ => mass_nonneg _ _ _)).trans
        (sum_image_le_of_nonneg (fun _ _ => mass_nonneg _ _ _))
    _ ≤ _ := by
      rw [sum_comm]
      apply (sum_le_card_nsmul _ _ _ he).trans_eq
      rw [nsmul_eq_mul, show P = _ from rfl, card_product, Nat.cast_mul]

/-- Sum a weighted Fourier energy using a small background and a cover of
the exceptional frequencies. Covers may overlap freely. -/
theorem spectral_cover (hwrap : NoWrap f U) (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F)
    (hp : ∀ r ∈ R, ∀ k, ‖hat (chirp (x r) f) k‖ ≤ E)
    (w : ZMod N → ZMod N → ℂ) (b : ZMod N → ℝ) (hb : ∀ u ∈ U, 0 ≤ b u)
    (hD : 0 ≤ D) (hw : ∀ u ∈ U, ∀ k ∈ K, ‖w u k‖ ≤ D)
    (hlarge : ∀ u ∈ U, ∀ k ∈ K, b u < ‖w u k‖ → ∃ r ∈ R, ∃ i ∈ I, k = line (x r) i u) :
    ‖∑ u ∈ U, ∑ k ∈ K, (mass f u k:ℂ) * w u k‖ ≤
      (∑ u ∈ U, b u) * F^4 + D * ((R.card:ℝ) * I.card * stripEnergy E f) := by
  let S (u : ZMod N) := K.filter (fun k => b u < ‖w u k‖)
  have hc : ∀ u ∈ U, ∀ k ∈ S u, ∃ r ∈ R, ∃ i ∈ I, k = line (x r) i u := by
    intro u hu k hk
    exact hlarge u hu k (mem_filter.mp hk).1 (mem_filter.mp hk).2
  have hcov := cover_energy hwrap hp S hc
  apply (norm_sum_le _ _).trans
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hcov hD))
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  apply (norm_sum_le _ _).trans
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (mass_le hF hf u K) (hb u hu)) le_rfl)
  unfold S
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul, Complex.norm_of_nonneg (mass_nonneg f u k), mul_comm (mass f u k)]
  split
  · exact le_add_of_nonneg_of_le (mul_nonneg (hb u hu) (mass_nonneg _ _ _))
      (mul_le_mul_of_nonneg_right (hw _ hu _ hk) (mass_nonneg _ _ _))
  · rw [mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt (by assumption)) (mass_nonneg _ _ _)

/- ## A concrete cover for the hyperbolic shifts -/

def offsets (P : ℕ) := Icc (-(P:ℤ)) (P:ℤ)

def fractions (Q L : ℕ) := Icc 1 Q ×ˢ offsets L

def slope (X : ℝ) (p : ℕ × ℤ) := -(p.2:ℝ) / (p.1 * X)

def angle (X : ℝ) (u : ZMod N) (k : ℤ) :=
  -(k:ℝ)*X / (N * (u.val:ℝ))

def radius (A B : ℕ) (T : ℝ) := 24*T^3 / ((A:ℝ)*B)

variable {Q L P A B : ℕ} {X Ω T ρ : ℝ}

theorem mem_offsets {k : ℤ} : k ∈ offsets P ↔ |(k:ℝ)| ≤ P := by
  rw [offsets, mem_Icc, abs_le]
  norm_cast

theorem offsets_card (P : ℕ) : (offsets P).card = 2*P+1 := by
  rw [offsets, Int.card_Icc]
  omega

theorem fractions_card (Q L : ℕ) : (fractions Q L).card = Q * (2*L+1) := by
  rw [fractions, card_product, offsets_card, Nat.card_Icc, Nat.add_sub_cancel]

end PrimeReduction.Cyclic
end
end

/- ## GridTail -/
section
/-
# Centered frequencies and difference estimates

The band cutoff is a real number. Its complement is controlled by a
cyclic first difference. For chirped sequences the high-frequency
estimate reduces the required cancellation to a finite central band.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {F L R E : ℝ} {f : ZMod N → ℂ}

def band (N : ℕ) [NeZero N] (R : ℝ) : Finset (ZMod N) :=
  univ.filter fun k : ZMod N => |(k.valMinAbs:ℝ)| ≤ R

theorem mem_band {k : ZMod N} : k ∈ band N R ↔ |(k.valMinAbs:ℝ)| ≤ R := by
  simp [band]

private lemma N_pos (N : ℕ) [NeZero N] : 0 < (N:ℝ) :=
  by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

theorem chord_centered (k : ZMod N) :
    4 * |(k.valMinAbs:ℝ)| / N ≤ ‖ZMod.stdAddChar k - 1‖ := by
  have hn := N_pos N
  have h : |(k.valMinAbs:ℝ)/N| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    have hlo : -(N:ℝ) < (k.valMinAbs:ℝ)*2 := by exact_mod_cast k.valMinAbs_mem_Ioc.1
    have hhi : (k.valMinAbs:ℝ)*2 ≤ N := by exact_mod_cast k.valMinAbs_mem_Ioc.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he := le_norm_phase_sub_one h
  rw [← stdAddChar_int, ZMod.coe_valMinAbs, abs_div, abs_of_pos hn, ← mul_div_assoc] at he
  exact he

theorem outside_chord {k : ZMod N} (hk : k ∉ band N R) :
    4*R/N ≤ ‖ZMod.stdAddChar k - 1‖ := by
  rw [mem_band] at hk
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_of_not_ge hk) (by norm_num : (0:ℝ) ≤ 4))
      (N_pos N).le).trans (chord_centered k)

/-- Uniform first differences bound the energy outside an arbitrary band. -/
theorem energy_outside_band (hR : 0 < R) (hd : ∀ t, ‖diff f t‖ ≤ L) :
    (∑ k ∈ univ \ band N R, ‖hat f k‖^2) ≤ (L / (4*R/N))^2 := by
  have hn := N_pos N
  have hlow := tail_energy f (univ \ band N R)
    (by positivity : 0 ≤ 4*R/N) (fun k hk => outside_chord (mem_sdiff.mp hk).2)
  have hhi : ∑ t : ZMod N, ‖diff f t‖^2 ≤ (N:ℝ)*L^2 := by
    simpa only [nsmul_eq_mul, card_univ, ZMod.card] using
      sum_le_card_nsmul univ (fun t => ‖diff f t‖^2) (L^2)
        (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hd t) 2)
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact hlow.trans ((mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hn.le)).trans_eq
    (inv_mul_cancel_left₀ hn.ne' _))

/-- A small central band and an a priori difference bound control every
Fourier coefficient. -/
theorem all_of_band (hR : 0 < R) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hL : L ≤ (4*R/N)*E) (hlow : ∀ k ∈ band N R, ‖hat f k‖ ≤ E) :
    ∀ k, ‖hat f k‖ ≤ E := by
  intro k
  by_cases hk : k ∈ band N R
  · exact hlow _ hk
  have hn := N_pos N
  have hhi : ∑ t : ZMod N, ‖diff f t‖ ≤ (N:ℝ)*L := by
    simpa only [nsmul_eq_mul, card_univ, ZMod.card] using
      sum_le_card_nsmul univ (fun t => ‖diff f t‖) L (fun t _ => hd t)
  apply le_of_mul_le_mul_left _ (show 0 < 4*R/N by positivity)
  apply (mul_le_mul_of_nonneg_right (outside_chord hk) (norm_nonneg _)).trans
  apply (variation_bound f k).trans
  apply (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hn.le)).trans
  rwa [inv_mul_cancel_left₀ hn.ne']

theorem phase_lipschitz (x y : ℝ) : ‖phase x - phase y‖ ≤ 2*Real.pi*|x-y| := by
  have he : phase x - phase y = (phase (x-y) - 1) * phase y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, norm_phase, mul_one]
  exact norm_phase_sub_one_le _

omit [NeZero N] in
theorem diff_pair_bound (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (u t : ZMod N) : ‖diff (pair f u) t‖ ≤ 2 * F * L := by
  have he : diff (pair f u) t =
      diff f t * conj (f (t+u+1)) + f t * conj (diff f (t+u)) := by
    simp only [diff, pair, add_right_comm t 1 u, map_sub]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  exact (add_le_add
    (mul_le_mul (hd _) (hf _) (norm_nonneg _) ((norm_nonneg _).trans (hd t)))
    (mul_le_mul (hf _) (hd _) (norm_nonneg _) hF)).trans_eq (by ring)

theorem diff_chirp_bound (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F)
    (hpad : ∀ t, f t ≠ 0 → t.val + 1 < N)
    (hd : ∀ t, ‖diff f t‖ ≤ L) (x : ℝ) (t : ZMod N) :
    ‖diff (chirp x f) t‖ ≤ L + F * (2*Real.pi * (|x| * N)) := by
  let P (s : ZMod N) := phase (x * (s.val:ℝ)^2 / 2)
  have he : diff (chirp x f) t =
      diff f t * P (t+1) + f t * (P (t+1) - P t) := by
    simp only [diff, chirp, P]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, show ‖P (t+1)‖ = 1 from norm_phase _, mul_one]
  apply add_le_add (hd t)
  by_cases hz : f t = 0
  · rw [hz, zero_mul, norm_zero]; positivity
  have hv : (t+1).val = t.val+1 := by
    simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using
      ZMod.val_natCast_of_lt (hpad _ hz)
  have ht : (t.val:ℝ)+1 ≤ N := by exact_mod_cast (hpad t hz).le
  rw [norm_mul]
  apply mul_le_mul (hf _) _ (norm_nonneg _) hF
  apply (phase_lipschitz _ _).trans
  rw [hv, Nat.cast_add, Nat.cast_one, show x*((t.val:ℝ)+1)^2/2-x*(t.val:ℝ)^2/2 =
    x*((t.val:ℝ)+1/2) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t.val:ℝ)+1/2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    (by positivity)

/-- Only the central band requires an independent quadratic-phase estimate. -/
theorem chirp_of_band {x G : ℝ} (hG : |x| ≤ G)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hpad : ∀ t, f t ≠ 0 → t.val + 1 < N)
    (hd : ∀ t, ‖diff f t‖ ≤ L) (hR : 0 < R)
    (hL : L + F * (2*Real.pi * (G * N)) ≤ (4*R/N)*E)
    (hlow : ∀ k ∈ band N R, ‖hat (chirp x f) k‖ ≤ E) :
    ∀ k, ‖hat (chirp x f) k‖ ≤ E := by
  apply all_of_band hR _ hL hlow
  intro t
  apply (diff_chirp_bound hF hf hpad hd x t).trans
  gcongr

end PrimeReduction.Cyclic
end
end

/- ## Hyperbola -/
section
/-
# The hyperbolic family of four-point correlations

A Fourier estimate for integer shifts of the form floor(abX/u). The
support, first differences, band sizes, rational grid and losses are all
finite. The cancellation input is required only for a finite list of
quadratic phases.
-/

open Finset
noncomputable section
namespace PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {B : ℕ} {X F L R E ρ : ℝ}
    {f : ZMod N → ℂ} {U V : Finset (ZMod N)} {S : ZMod N → Finset ℕ}

def vShift (X : ℝ) (a b : ℕ) (u : ZMod N) := ⌊(a:ℝ)*b*X/u.val⌋₊

/- ## The finite hyperbola bound -/

/-- Free cutoffs for the finite estimate. The three integer cutoffs bound
the denominator, absolute numerator and integer frequency offset. -/
structure Parameters where
  T : ℝ
  Ω : ℝ
  freq : ℝ
  chirpFreq : ℝ
  denom : ℕ
  num : ℕ
  offset : ℕ

/-- Scalar inequalities for the cutoffs. Here F bounds the weight, L its
first difference, and E the normalized quadratic exponential sums. -/
structure Admissible (p : Parameters) (X : ℝ) (A B : ℕ) (U : Finset (ZMod N))
    (F L E : ℝ) : Prop where
  large : 1 ≤ p.T
  sideA : 2*p.T ≤ A
  sideB : 12*p.T^3 ≤ B
  denom : 2*p.T ≤ p.denom
  num : 2*p.T*p.Ω + radius A B p.T ≤ p.num
  freq : 0 < p.freq
  angle : ∀ u ∈ U, p.freq * X ≤ p.Ω * (N * (u.val:ℝ))
  offset : ∀ u ∈ U, radius A B p.T * (N * (u.val:ℝ) / X) + 1/2 ≤ p.offset
  chirpFreq : 0 < p.chirpFreq
  variation : L + F * (2*Real.pi * ((p.num/X) * N)) ≤ (4*p.chirpFreq/N)*E

/-- The only cancellation hypothesis used in the finite hyperbola estimate. -/
def CentralBound (p : Parameters) (X : ℝ) (f : ZMod N → ℂ) (E : ℝ) :=
  ∀ q ∈ fractions p.denom p.num, ∀ k ∈ band N p.chirpFreq,
    ‖hat (chirp (slope X q) f) k‖ ≤ E

end PrimeReduction.Cyclic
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

def four (g : ℕ → ℝ) (x u v : ℕ) :=
  g x * g (x+u) * (g (x+v) * g (x+u+v))

def plainCorr (X H : ℕ) (g : ℕ → ℝ) (u v : ℕ) :=
  ∑ x ∈ Icc (X-H) (X+H), four g x u v

def quadWave (X H : ℕ) (g : ℕ → ℝ) (α β : ℝ) : ℂ :=
  ∑ n ∈ Icc (X-H) (X+H), (g n:ℂ) *
    phase (α * ((n:ℝ) - (↑(X-H):ℝ))^2 + β * ((n:ℝ) - (↑(X-H):ℝ)))

def pad (N X H : ℕ) (g : ℕ → ℝ) (t : ZMod N) : ℂ := (g (X-H+t.val) : ℂ)

variable {N : ℕ} [NeZero N] {X H u v : ℕ} {g : ℕ → ℝ} {F L E : ℝ}

theorem Window.zero_of_out (h : Window X H g F L) {x : ℕ}
    (hx : x ∉ Icc (X-H) (X+H)) : g x = 0 :=
  Classical.byContradiction fun hne => hx (h.support _ hne)

theorem Window.corr_large (h : Window X H g F L) (hu : 2*H < u) (v : ℕ) :
    plainCorr X H g u v = 0 := by
  refine sum_eq_zero fun x hx => ?_
  have hz : g (x+u) = 0 := by
    apply h.zero_of_out
    have hX := h.sep
    simp only [mem_Icc] at hx ⊢
    omega
  simp [four,hz]

omit [NeZero N] in
theorem Window.pad_size (h : Window X H g F L) (t : ZMod N) : ‖pad N X H g t‖ ≤ F := by
  rw [pad, Complex.norm_real, Real.norm_eq_abs]
  exact h.size _

omit [NeZero N] in
theorem Window.pad_support (h : Window X H g F L) (t : ZMod N) (ht : pad N X H g t ≠ 0) :
    t.val ≤ 2*H := by
  have h₀ : g (X-H+t.val) ≠ 0 := fun he => ht (by simp [pad,he])
  have h₁ := mem_Icc.mp (h.support _ h₀)
  omega

theorem add_val {t : ZMod N} {u : ℕ} (h : t.val + u < N) :
    (t+(u:ZMod N)).val = t.val + u := by
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using ZMod.val_natCast_of_lt h

theorem Window.pad_diff (h : Window X H g F L) (hN : 2*H+1 < N) (t : ZMod N) :
    ‖diff (pad N X H g) t‖ ≤ L := by
  have hX := h.sep
  rw [diff, pad, pad, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases ht : t.val+1 < N
  · have he : (t+1).val = t.val+1 := by simpa only [Nat.cast_one] using add_val ht
    rw [he, ← Nat.add_assoc]
    exact h.step _
  · have he : t.val+1 = N := by have := t.val_lt; omega
    have ht₀ : t+1 = 0 := by
      have hz := congrArg (fun n : ℕ => (n : ZMod N)) he
      simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_self] using hz
    have hout : g (X-H+t.val) = 0 := h.zero_of_out (by rw [mem_Icc]; omega)
    have hlo : g (X-H-1) = 0 := h.zero_of_out (by rw [mem_Icc]; omega)
    have hstep := h.step (X-H-1)
    rw [hlo, show X-H-1+1 = X-H by omega] at hstep
    simpa only [ht₀, ZMod.val_zero, Nat.add_zero, hout] using hstep

private lemma pad_sum (hX : H < X) (hN : 2*H < N)
    (f : ZMod N → ℂ) (G : ℕ → ℂ)
    (hs : ∀ t, f t ≠ 0 → t.val ≤ 2*H)
    (he : ∀ t : ZMod N, t.val ≤ 2*H → f t = G (X-H+t.val)) :
    (∑ t : ZMod N, f t) = ∑ n ∈ Icc (X-H) (X+H), G n := by
  rw [← sum_filter_of_ne (p := fun t : ZMod N => t.val ≤ 2*H) (fun t _ => hs t)]
  apply sum_bij' (fun t _ => X-H+t.val)
    (fun n _ => ((n-(X-H):ℕ):ZMod N))
  · intro t ht
    rw [mem_Icc]
    have h := (mem_filter.mp ht).2
    omega
  · intro n hn
    have h := mem_Icc.mp hn
    simp only [mem_filter, mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro t _
    simp only [Nat.add_sub_cancel_left, ZMod.natCast_zmod_val]
  · intro n hn
    have h := mem_Icc.mp hn
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  · exact fun t ht => he t (mem_filter.mp ht).2

theorem Window.corr_pad (h : Window X H g F L) (hN : 2*H+u+v < N) :
    (plainCorr X H g u v : ℂ) =
      N * corr (pair (pad N X H g) u) (pair (pad N X H g) u) v := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [corr, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, plainCorr, Complex.ofReal_sum]
  symm
  apply pad_sum h.sep (by omega)
  · intro t ht
    apply h.pad_support t
    intro hz
    apply ht
    simp [pair, hz]
  · intro t ht
    have hv := add_val (u := v) (by omega : t.val + v < N)
    have hu := add_val (u := u) (by omega : t.val + u < N)
    have huv := add_val (t := t+(v:ZMod N)) (u := u) (by omega)
    simp only [pair, pad, hv, hu, huv, four, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [show X-H+(t.val+v+u) = X-H+t.val+u+v by omega]
    simp only [Nat.add_assoc]

/-- The chirped coefficient is the ordinary quadratic sum with origin
at the left endpoint divided by the cyclic group order. -/
theorem Window.hat_pad (h : Window X H g F L) (hN : 2*H < N)
    (x : ℝ) (k : ZMod N) :
    hat (chirp x (pad N X H g)) k =
    (N:ℂ)⁻¹ * quadWave X H g (x/2) (-(k.valMinAbs:ℝ)/N) := by
  rw [hat_apply, quadWave]
  congr 1
  apply pad_sum h.sep hN
  · intro t ht
    apply h.pad_support t
    intro hz
    exact ht (by simp [chirp, hz])
  · intro t _
    have hc := char_neg_mul t k.valMinAbs
    rw [ZMod.coe_valMinAbs] at hc
    rw [hc, chirp, pad, mul_left_comm, ← phase_add]
    congr 2
    rw [Nat.cast_add]
    ring

end PrimeReduction.Lattice
end
end

/- ## SlabGrid -/
section
/-
# Reciprocal slabs and the cyclic hyperbola

The interval (d/(m+1),d/m] contains exactly the positive integers u
with d/u=m. This lets us transfer the estimate for cyclic correlations
to a sum over the original dyadic block, with no discretization loss yet.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

def slab (d m : ℕ) := Ioc (d/(m+1)) (d/m)

def slabRows (X M A u : ℕ) :=
  (Icc 1 A).filter (fun a => M*u ≤ a*X ∧ a*X < 2*M*u)

def gridRows (N H : ℕ) [NeZero N] :=
  univ.filter (fun u : ZMod N => 1 ≤ u.val ∧ u.val ≤ 2*H)

variable {N : ℕ} [NeZero N] {X H M A B m a b u d : ℕ}
    {g : ℕ → ℝ} {F L E : ℝ}

theorem mem_gridRows {r : ZMod N} :
    r ∈ gridRows N H ↔ 1 ≤ r.val ∧ r.val ≤ 2*H := by simp [gridRows]

theorem slabRows_size (hX : 0 < X) (M A u : ℕ) :
    ((slabRows X M A u).card:ℝ) ≤ 2*M/(X:ℝ) * u := by
  have hs : slabRows X M A u ⊆ Icc 1 (2*M*u/X) := by
    intro a ha
    obtain ⟨ha',_,hhi⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha').1,(Nat.le_div_iff_mul_le hX).mpr hhi.le⟩
  have hc : (slabRows X M A u).card ≤ 2*M*u/X := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hs
  apply (Nat.cast_le.mpr hc).trans
  apply Nat.cast_div_le.trans_eq
  push_cast
  ring

theorem slab_shift_le (hu : 0 < u) (ha : a ∈ slabRows X M A u)
    (hb : b ∈ Icc 1 B) : a*b*X/u ≤ 2*M*B := by
  have hhi := (mem_filter.mp ha).2.2
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
  apply le_trans _ (Nat.mul_le_mul_left (2*M) hb₂)
  apply le_of_lt
  rw [Nat.div_lt_iff_lt_mul hu]
  calc
    _ = a*X*b := by ring
    _ < 2*M*u*b := Nat.mul_lt_mul_of_pos_right hhi hb₁
    _ = _ := by ring

omit [NeZero N] in
theorem vShift_int (u : ZMod N) (X a b : ℕ) :
    vShift X a b u = a*b*X/u.val := by
  rw [vShift, ← Nat.cast_mul, ← Nat.cast_mul, Nat.floor_div_eq_div]

/- ## The disjoint union of reciprocal slabs -/

theorem mem_slab (hm : 0 < m) (hu : 0 < u) : u ∈ slab d m ↔ d/u = m := by
  rw [slab, mem_Ioc, Nat.div_lt_iff_lt_mul (Nat.succ_pos m), Nat.le_div_iff_mul_le hm,
    Nat.mul_comm u (m+1), Nat.mul_comm u m, ← Nat.div_lt_iff_lt_mul hu,
    ← Nat.le_div_iff_mul_le hu]
  omega

theorem slab_pos (hu : u ∈ slab d m) : 0 < u :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hu).1

private lemma valid_row (hu : 0 < u) : M*u ≤ d ∧ d < 2*M*u ↔ d/u ∈ Ico M (2*M) := by
  rw [mem_Ico, Nat.le_div_iff_mul_le hu, Nat.div_lt_iff_lt_mul hu]

theorem sum_slabs (hM : 0 < M) (d R : ℕ) (f : ℕ → ℝ) (hf : ∀ u, R < u → f u = 0) :
    (∑ m ∈ Ico M (2*M), ∑ u ∈ slab d m, f u) =
      ∑ u ∈ Icc 1 R with M*u ≤ d ∧ d < 2*M*u, f u := by
  rw [sum_sigma' (σ := fun _ : ℕ => ℕ)]
  apply sum_bij_ne_zero (fun p _ _ => p.2)
  · rintro ⟨m,u⟩ hp hne
    obtain ⟨hm,hu⟩ := mem_sigma.mp hp
    have hu₀ := slab_pos hu
    have he := (mem_slab (hM.trans_le (mem_Ico.mp hm).1) hu₀).mp hu
    have hub : u ≤ R := le_of_not_gt (fun h => hne (hf _ h))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hu₀,hub⟩,(valid_row hu₀).mpr (by rwa [he])⟩
  · rintro ⟨m,u⟩ hp _ ⟨n,v⟩ hq _ he
    obtain ⟨hm,hu⟩ := mem_sigma.mp hp
    obtain ⟨hn,hv⟩ := mem_sigma.mp hq
    have he₁ := (mem_slab (hM.trans_le (mem_Ico.mp hm).1) (slab_pos hu)).mp hu
    have he₂ := (mem_slab (hM.trans_le (mem_Ico.mp hn).1) (slab_pos hv)).mp hv
    change u = v at he
    subst v
    have hmn : m = n := he₁.symm.trans he₂
    subst n
    rfl
  · intro u hu hne
    obtain ⟨hu',hv⟩ := mem_filter.mp hu
    have hu₀ : 0 < u := (mem_Icc.mp hu').1
    have hm := (valid_row hu₀).mp hv
    refine ⟨⟨d/u,u⟩,mem_sigma.mpr ⟨hm,?_⟩,hne,rfl⟩
    exact (mem_slab (hM.trans_le (mem_Ico.mp hm).1) hu₀).mpr rfl
  · intros; rfl

end PrimeReduction.Lattice
end
end

/- ## FourthMoment -/
section
/-
# A fourth-moment reduction on finite dyadic rectangles

All intervals, the product support and the two Cauchy--Schwarz bounds
are explicit. Only one factor needs a dyadic subdivision.
-/

open Finset
noncomputable section
namespace PrimeReduction

/-- A product weight with both endpoints included. -/
def productWeight (X H : ℕ) (g : ℕ → ℝ) (m n : ℕ) : ℝ :=
  if m*n ∈ Icc (X-H) (X+H) then g (m*n) else 0

/-- The fourth moment on a rectangle. This form is nonnegative. -/
def fourth (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ t, ∑ v ∈ t, (∑ m ∈ s, w m n * w m v)^2

theorem fourth_nonneg (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) : 0 ≤ fourth s t w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable {X H M U : ℕ} {g a b : ℕ → ℝ}

theorem productWeight_support {m n : ℕ} (h : productWeight X H g m n ≠ 0) :
    m*n ∈ Icc (X-H) (X+H) := by
  by_contra hn
  exact h (if_neg hn)

/- ## Splitting one variable into dyadic intervals -/

variable {E : ℝ}

theorem productWeight_comm (X H : ℕ) (g : ℕ → ℝ) (m n : ℕ) :
    productWeight X H g m n = productWeight X H g n m := by
  unfold productWeight
  rw [Nat.mul_comm]

end PrimeReduction
end
end

/- ## PositiveShifts -/
section
/-
# Positive shifts in the fourth moment

First split both pairs by order, keeping the diagonals. The support of
the product weight bounds the two shifts. The final estimate allows
every base row in the dyadic block and accounts for the upper boundary.
-/

open Finset
noncomputable section
namespace PrimeReduction

/-- The four corners for two rows and two columns. -/
def box (w : ℕ → ℕ → ℝ) (m k n v : ℕ) : ℝ :=
  w m n * w k n * (w m v * w k v)

/-- The mass of the repeated-row terms. Transposing gives the
corresponding repeated-column terms. -/
def repeated (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ s, (∑ n ∈ t, w m n ^ 2) ^ 2

/-- The pairs with distinct rows and distinct columns, in increasing order. -/
def increasing (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ s, ∑ k ∈ s with m < k, ∑ n ∈ t, ∑ v ∈ t with n < v, box w m k n v

private lemma symmetric_split (s : Finset ℕ) (F : ℕ → ℕ → ℝ) (h : ∀ i j, F i j = F j i) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) =
    (∑ i ∈ s, F i i) + 2 * (∑ i ∈ s, ∑ j ∈ s with i < j, F i j) := by
  have he (i j : ℕ) : F i j =
      (if i = j then F i j else 0) + (if i < j then F i j else 0) +
      (if j < i then F j i else 0) := by
    rcases lt_trichotomy i j with hl | he | hg
    · simp [hl, hl.ne, hl.not_gt]
    · simp [he]
    · simp [hg, hg.ne', hg.not_gt, h j i]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((if i = j then F i j else 0) +
          (if i < j then F i j else 0) + (if j < i then F j i else 0)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq]
      rw [sum_comm (f := fun i j => if j < i then F j i else 0), two_mul, ← add_assoc]
      simp only [sum_filter]
      congr 2
      exact sum_congr rfl fun i hi => if_pos hi

private lemma square_split (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i)^2 =
    (∑ i ∈ s, f i ^ 2) + 2 * (∑ i ∈ s, ∑ j ∈ s with i < j, f i * f j) := by
  simp only [sq, sum_mul_sum]
  exact symmetric_split s (fun i j => f i * f j) fun _ _ => mul_comm _ _

theorem fourth_transpose (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    fourth s t w = fourth t s (fun n m => w m n) := by
  simp only [fourth, sq, sum_mul_sum]
  simp_rw [← sum_product' (s := s) (t := s), ← sum_product' (s := t) (t := t)]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

private lemma ordered_diagonal_le (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    2 * (∑ m ∈ s, ∑ k ∈ s with m < k, ∑ n ∈ t, (w m n * w k n)^2) ≤
    repeated t s (fun n m => w m n) := by
  simp_rw [sum_comm (t := t)]
  rw [mul_sum, repeated]
  refine sum_le_sum fun n _ => ?_
  rw [square_split]
  simp only [mul_pow]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact ordering of the two off-diagonal pairs. The inequality counts
the common diagonal twice. -/
theorem fourth_le_diagonals (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    fourth s t w ≤ repeated s t w + repeated t s (fun n m => w m n) +
      4 * increasing s t w := by
  have hs (m k : ℕ) : (∑ n ∈ t, w m n * w k n)^2 =
      (∑ n ∈ t, w k n * w m n)^2 := by simp only [mul_comm (w m _)]
  have hdiag := ordered_diagonal_le s t w
  have hsq (m k : ℕ) : (∑ n ∈ t, w m n * w k n)^2 =
      (∑ n ∈ t, (w m n * w k n)^2) + 2 * ∑ n ∈ t, ∑ v ∈ t with n < v, box w m k n v :=
    square_split _ _
  rw [fourth_transpose, fourth,
    symmetric_split s (fun m k => (∑ n ∈ t, w m n * w k n)^2) hs]
  have he : (∑ m ∈ s, (∑ n ∈ t, w m n * w m n)^2) = repeated s t w := by
    simp only [repeated, sq]
  rw [he]
  simp only [hsq, sum_add_distrib, ← mul_sum, increasing]
  linarith

/- ## Geometry of the support and diagonal estimates -/

variable {M X H A B : ℕ} {K : ℝ} {g : ℕ → ℝ}

theorem productWeight_bound (hK : 0 ≤ K)
    (hg : ∀ x ∈ Icc (X-H) (X+H), |g x| ≤ K) (m n : ℕ) :
    |productWeight X H g m n| ≤ K := by
  unfold productWeight
  split
  · exact hg _ (by assumption)
  · rwa [abs_zero]

/- ## Reindexing positive differences -/

/- ## The cost of extending the upper row boundary -/

/-- A deterministic boundary and diagonal error for the dyadic moment. -/
def shiftError (M A B : ℕ) (K : ℝ) : ℝ :=
  ((B:ℝ)+1) * K^4 * (M * ((A:ℝ)+B+2) + 4 * (A:ℝ)^2 * B)

end PrimeReduction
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

def variation (F L : ℝ) := 4 * F^3 * L

def slabLoss (X H M A B : ℕ) (F L : ℝ) : ℝ :=
  (A:ℝ)*B * ((2*(H:ℝ)+1) * (6 * variation F L * (A*(X:ℝ)/(M:ℝ)^2+B) + F^4/M)) +
  B * (2*(H:ℝ)+1) * F^4 * (2*(M:ℝ)^2/X) * logScale X

def drift (X M A B ℓ : ℕ) : ℝ :=
  ((ℓ:ℝ)+A) * (2+B+(ℓ:ℝ)*X/(M:ℝ)^2) + B*((ℓ:ℝ)+A)

def cellLoss (X H M A B ℓ K : ℕ) (F L : ℝ) : ℝ :=
  let D := drift X M A B ℓ
  let Z := variation F L
  let T := 2*(H:ℝ)+1
  (A:ℝ)*B *
    (ℓ * (((B:ℝ)+1)*F^4 + T*F^4/M) +
     M * (2*((B:ℝ)+1)*Z*D + T*(Z*D/M + F^4*ℓ/(M:ℝ)^2)) +
     M * (4*(M:ℝ)*((B:ℝ)+1)*Z * logScale X * ((1:ℝ)/K + 10000*logScale X/ℓ)))

variable {N : ℕ} [NeZero N]

structure BlockReady (p : Parameters) (V : Finset (ZMod N))
    (X H M A B ℓ K : ℕ) (F L E : ℝ) : Prop where
  pad : 4*H + 2*M*B + 1 < N
  rows : V ⊆ gridRows N H
  cuts : Admissible p X A B V F L E
  shiftA : 4*M*H/(X-H) ≤ A
  shiftB : 2*H/M ≤ B
  shortA : A ≤ X
  cell : 1 ≤ ℓ
  modes : 1 ≤ K
  cellWidth : 2*ℓ ≤ M
  bandWidth : 2*K ≤ M
  slopeRound : K*ℓ ≤ M
  slopeStep : K*X*ℓ^2 ≤ M^3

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

theorem abs_sum_card {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, |f i| ≤ D) : |∑ i ∈ s, f i| ≤ (s.card:ℝ)*D := by
  rw [← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ h)

theorem Window.Xpos (h : Window X H g F L) : 0 < X := (Nat.zero_le _).trans_lt h.sep

theorem Window.card (h : Window X H g F L) :
    ((Icc (X-H) (X+H)).card:ℝ) = 2*(H:ℝ)+1 := by
  have hX := h.sep
  rw [Nat.card_Icc, show X+H+1-(X-H) = 2*H+1 by omega]
  push_cast
  rfl

theorem Window.var_nonneg (h : Window X H g F L) : 0 ≤ variation F L := by
  have := h.nonneg
  have := h.diff_nonneg
  unfold variation
  positivity

private lemma Window.step_ordered (h : Window X H g F L) (hle : m ≤ n) :
    |g n - g m| ≤ L * ((n:ℝ)-m) := by
  have hw := abs_sum_card (s := Ico m n) (f := fun i => g (i+1) - g i) (fun i _ => h.step i)
  rw [sum_Ico_sub g hle, Nat.card_Ico, Nat.cast_sub hle, mul_comm] at hw
  exact hw

theorem Window.lipschitz (h : Window X H g F L) (m n : ℕ) :
    |g m - g n| ≤ L * |(m:ℝ)-n| := by
  rcases le_total n m with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle : (n:ℝ) ≤ m))]
    exact h.step_ordered hle
  · rw [abs_sub_comm, abs_sub_comm (m:ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle : (m:ℝ) ≤ n))]
    exact h.step_ordered hle

private lemma product_move {x y x' y' C W : ℝ} (hx : |x'| ≤ C) (hy : |y| ≤ C)
    (hxx : |x-x'| ≤ W) (hyy : |y-y'| ≤ W) :
    |x*y - x'*y'| ≤ 2*C*W := by
  have hC := (abs_nonneg _).trans hx
  have hW := (abs_nonneg _).trans hxx
  rw [show x*y-x'*y' = (x-x')*y+x'*(y-y') by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hxx hy (abs_nonneg _) hW)
    (mul_le_mul hx hyy (abs_nonneg _) hC)).trans_eq (by ring)

theorem Window.pair_bound (h : Window X H g F L) (i j : ℕ) : |g i * g j| ≤ F^2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (h.size _) (h.size _) (abs_nonneg _) h.nonneg

theorem Window.four_bound (h : Window X H g F L) (x u v : ℕ) :
    |four g x u v| ≤ F^4 := by
  rw [four, abs_mul, show F^4 = F^2 * F^2 by ring]
  exact mul_le_mul (h.pair_bound _ _) (h.pair_bound _ _) (abs_nonneg _) (sq_nonneg _)

theorem Window.corner_move (h : Window X H g F L)
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ}
    (h₀ : |(a₀:ℝ)-b₀| ≤ D) (h₁ : |(a₁:ℝ)-b₁| ≤ D)
    (h₂ : |(a₂:ℝ)-b₂| ≤ D) (h₃ : |(a₃:ℝ)-b₃| ≤ D) :
    |g a₀ * g a₁ * (g a₂ * g a₃) - g b₀ * g b₁ * (g b₂ * g b₃)| ≤
      variation F L * D := by
  have hstep (i j : ℕ) (hi : |(i:ℝ)-j| ≤ D) : |g i - g j| ≤ L * D :=
    (h.lipschitz i j).trans (mul_le_mul_of_nonneg_left hi h.diff_nonneg)
  have hfirst := product_move (h.size b₀) (h.size a₁) (hstep _ _ h₀) (hstep _ _ h₁)
  have hsecond := product_move (h.size b₂) (h.size a₃) (hstep _ _ h₂) (hstep _ _ h₃)
  exact (product_move (h.pair_bound _ _) (h.pair_bound _ _) hfirst hsecond).trans_eq
    (by unfold variation; ring)

theorem Window.four_step (h : Window X H g F L) (x u v : ℕ) :
    |four g (x+1) u v - four g x u v| ≤ variation F L := by
  rw [← mul_one (variation F L)]
  apply h.corner_move <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem Window.four_move (h : Window X H g F L) (x u v u' v' : ℕ) :
    |four g x u v - four g x u' v'| ≤
      variation F L * (|(u:ℝ)-u'| + |(v:ℝ)-v'|) := by
  apply h.corner_move
  · rw [sub_self, abs_zero]; positivity
  · simp only [Nat.cast_add, add_sub_add_left_eq_sub]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · simp only [Nat.cast_add, add_sub_add_left_eq_sub]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · push_cast
    rw [show (x:ℝ)+u+v-(x+u'+v') = ((u:ℝ)-u')+((v:ℝ)-v') by ring]
    exact abs_add_le _ _

theorem Window.corr_bound (h : Window X H g F L) (u v : ℕ) :
    |plainCorr X H g u v| ≤ (2*(H:ℝ)+1)*F^4 := by
  rw [← h.card]
  exact abs_sum_card (fun _ _ => h.four_bound _ _ _)

theorem Window.corr_move (h : Window X H g F L) {u' v' : ℕ}
    (hd : |(u:ℝ)-u'| + |(v:ℝ)-v'| ≤ D) :
    |plainCorr X H g u v - plainCorr X H g u' v'| ≤ (2*(H:ℝ)+1)*(variation F L * D) := by
  rw [plainCorr, plainCorr, ← sum_sub_distrib, ← h.card]
  exact abs_sum_card fun x _ => (h.four_move x _ _ _ _).trans
    (mul_le_mul_of_nonneg_left hd h.var_nonneg)

end PrimeReduction.Lattice
end
end

/- ## SlabLoss -/
section
/-
# Replacing the row weight by a reciprocal slab

The bounds allow empty slabs. The harmonic loss in the horizontal shift
comes from whole-integer endpoint errors.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice

variable {X H M A B m a b u d : ℕ} {F L : ℝ} {g : ℕ → ℝ}

theorem quotient_upper (d : ℕ) (hm : 0 < m) :
    (d:ℝ)/m ≤ (↑(d/m):ℝ)+1 := by
  rw [div_le_iff₀ (by positivity), add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := d) hm).le

def slabMass (d m : ℕ) := ∑ u ∈ slab d m, (u:ℝ)⁻¹

private lemma slab_count (d : ℕ) (hm : 0 < m) :
    (d:ℝ)/(m*(m+1):ℝ) - 1 ≤ ((slab d m).card:ℝ) ∧
    ((slab d m).card:ℝ) ≤ (d:ℝ)/(m*(m+1):ℝ) + 1 := by
  have hle : d/(m+1) ≤ d/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    exact (Nat.mul_le_mul_left _ (Nat.le_succ m)).trans (Nat.div_mul_le_self d _)
  rw [slab, Nat.card_Ioc, Nat.cast_sub hle]
  have h₁ := quotient_upper d hm
  have h₂ := quotient_upper d (m := m+1) (Nat.succ_pos m)
  have h₃ : (↑(d/m) : ℝ) ≤ d/m := Nat.cast_div_le
  have h₄ : (↑(d/(m+1)) : ℝ) ≤ d/((m+1:ℕ):ℝ) := Nat.cast_div_le
  rw [Nat.cast_add, Nat.cast_one] at h₂ h₄
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (d:ℝ)/(m*((m:ℝ)+1)) = d/m - d/(m+1) := by field_simp; ring
  rw [he]
  constructor <;> linarith

private lemma slab_mass_bounds (hd : 0 < d) (hm : 0 < m) :
    1/((m:ℝ)+1) - m/d ≤ slabMass d m ∧ slabMass d m ≤ (m:ℝ)⁻¹ + (m+1)/d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlo (u : ℕ) (hu : u ∈ slab d m) : (m:ℝ)/d ≤ (u:ℝ)⁻¹ := by
    have hp : 0 < (u:ℝ) := by exact_mod_cast slab_pos hu
    have hu' := (Nat.le_div_iff_mul_le hm).mp (mem_Ioc.mp hu).2
    have : (m:ℝ)*u ≤ d := by exact_mod_cast (by rwa [Nat.mul_comm] : m*u ≤ d)
    rw [← one_div, div_le_div_iff₀ hd' hp, one_mul]
    exact this
  have hhi (u : ℕ) (hu : u ∈ slab d m) : (u:ℝ)⁻¹ ≤ (m+1)/d := by
    have hp : 0 < (u:ℝ) := by exact_mod_cast slab_pos hu
    have hu' := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp (mem_Ioc.mp hu).1
    rw [← one_div, div_le_div_iff₀ hp hd', one_mul, mul_comm]
    exact_mod_cast hu'.le
  obtain ⟨hc₁,hc₂⟩ := slab_count d hm
  constructor
  · apply le_trans _ (sum_le_sum hlo)
    rw [sum_const, nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc₁
      (by positivity : 0 ≤ (m:ℝ)/d))
    field_simp
  · apply (sum_le_sum hhi).trans
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc₂ (by positivity : 0 ≤ ((m:ℝ)+1)/d)).trans_eq ?_
    field_simp

/-- A per-row bound on the discrepancy of the harmonic weights. -/
theorem slab_mass_error (hM : 1 ≤ M) (hm : m ∈ Ico M (2*M)) (hd : 0 < d) :
    |(m:ℝ)⁻¹ - slabMass d m| ≤ 1/(M:ℝ)^2 + 2*M/d := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  obtain ⟨hm₀,hm₁⟩ := mem_Ico.mp hm
  have hmp : 0 < m := hM.trans hm₀
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmp
  have hle : (M:ℝ) ≤ m := by exact_mod_cast hm₀
  have hhi : (m:ℝ)+1 ≤ 2*M := by exact_mod_cast hm₁
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hgap : (m:ℝ)⁻¹ - 1/(m+1) ≤ 1/(M:ℝ)^2 := by
    rw [show (m:ℝ)⁻¹-1/(m+1) = 1/(m*(m+1)) by field_simp; ring, sq]
    gcongr
    linarith
  obtain ⟨h₁,h₂⟩ := slab_mass_bounds hd hmp
  have h₃ := div_le_div_of_nonneg_right hhi hd'.le
  have h₄ := div_le_div_of_nonneg_right (show (m:ℝ) ≤ 2*M by linarith) hd'.le
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ 1/(M:ℝ)^2 by positivity]

theorem slab_mass_le (hM : 1 ≤ M) (hm : m ∈ Ico M (2*M)) (hd : 0 < d)
    (hsq : M^2 ≤ 2*d) : slabMass d m ≤ 6/(M:ℝ) := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hinv := inv_anti₀ hM' (by exact_mod_cast (mem_Ico.mp hm).1 : (M:ℝ) ≤ m)
  have h₁ : 1/(M:ℝ)^2 ≤ 1/M := by field_simp; exact hm₁
  have hs : (M:ℝ)^2 ≤ 2*d := by exact_mod_cast hsq
  have h₂ : 2*(M:ℝ)/d ≤ 4/M := by field_simp; linarith
  have h₃ := (abs_le.mp (slab_mass_error hM hm hd)).1
  rw [← one_div (m:ℝ), ← one_div (M:ℝ)] at hinv
  rw [← one_div (m:ℝ)] at h₃
  linarith only [hinv,h₁,h₂,h₃,show 6/(M:ℝ) = 1/M + 1/M + 4/M by ring]

/-- Continuous mean replaced by the exact discrete mean over the product variable. -/
def meanRow (X H : ℕ) (g : ℕ → ℝ) (a b m : ℕ) :=
  (m:ℝ)⁻¹ * plainCorr X H g (a*X/m) (b*m)

end PrimeReduction.Lattice
end
end

/- ## CellGeometry -/
section
/-
# Integer geometry inside a lattice cell

If the cell begins at m and the row is m+t, the approximate product is
m*n + t*floor(X/m). The error estimates cover both possible supports.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice

variable {X H M A B ℓ m n t a b : ℕ} {g : ℕ → ℝ} {F L : ℝ}

/-- The integer span of the support gives a strict real inequality. -/
theorem span_lt (hM : 1 ≤ M) (hB : 2*H/M ≤ B) :
    2*(H:ℝ) < ((B:ℝ)+1)*M := by
  exact_mod_cast (Nat.div_lt_iff_lt_mul hM).mp (show 2*H/M < B+1 by omega)

theorem start_below (hX : 2*H ≤ X) (hsep : H < X) (hm : M ≤ m)
    (hw : 2*ℓ ≤ M) (ht : t < ℓ) : t*(X/m) < X-H := by
  by_cases hz : X/m = 0
  · rw [hz,Nat.mul_zero]; omega
  have h : 2*t*(X/m) < m*(X/m) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hz)
  rw [Nat.mul_assoc] at h
  have := Nat.mul_div_le X m
  omega

private lemma near_column (hM : 1 ≤ M) (hm : M ≤ m) (hB : 2*H/M ≤ B)
    (ht : t < ℓ) {c x : ℕ} (hc : m ≤ c) (hx : x ∈ Icc (X-H) (X+H))
    (he : (c:ℝ) * ((n:ℝ) - ↑(X/m)) = x - ((m:ℝ)+t) * ↑(X/m)) :
    |(n:ℝ) - ↑(X/m)| ≤ 2+B+(ℓ:ℝ)*X/(M:ℝ)^2 := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hc' : (m:ℝ) ≤ c := by exact_mod_cast hc
  have ht' : (t:ℝ) ≤ ℓ := by exact_mod_cast ht.le
  have hmp : 0 < (m:ℝ) := hM'.trans_le hm'
  have hy : |(x:ℝ)-X| ≤ H := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
    rw [abs_sub_le_iff]
    have h₃ : (X:ℝ) ≤ x+H := by exact_mod_cast (show X ≤ x+H by omega)
    have h₄ : (x:ℝ) ≤ X+H := by exact_mod_cast h₂
    constructor <;> linarith
  have hs : (H:ℝ) ≤ ((B:ℝ)+1)*m := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (B:ℝ)+1))
    linarith [span_lt hM hB, Nat.cast_nonneg (α := ℝ) H]
  have hrem : |(X:ℝ) - m * ↑(X/m:ℕ)| ≤ m := by
    have hlow : (m:ℝ)*↑(X/m:ℕ) ≤ X := by exact_mod_cast Nat.mul_div_le X m
    have hhi : (X:ℝ) ≤ ↑(X/m:ℕ)*m+(m:ℝ) :=
      by exact_mod_cast (Nat.lt_div_mul_add (a := X) (hM.trans hm)).le
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith
  have hδ : (t:ℝ)*↑(X/m:ℕ) ≤ m*((ℓ:ℝ)*X/(M:ℝ)^2) := by
    apply le_trans (mul_le_mul ht' (Nat.cast_div_le (m := X) (n := m))
      (by positivity) (by positivity))
    calc
      _ ≤ (ℓ:ℝ)*(X/M) := by gcongr
      _ = (M:ℝ)*(ℓ*X/(M:ℝ)^2) := by field_simp
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_left _ hmp
  apply (mul_le_mul_of_nonneg_right hc' (abs_nonneg _)).trans
  rw [← abs_of_pos (hmp.trans_le hc'), ← abs_mul, he,
    show (x:ℝ)-((m:ℝ)+t)*↑(X/m:ℕ) =
      ((x:ℝ)-X) + (X - (m:ℝ)*↑(X/m:ℕ)) - t*↑(X/m:ℕ) by ring]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)*↑(X/m:ℕ))]
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add (hy.trans hs) hrem)) hδ).trans_eq
    (by ring)

private lemma corner_distance (h₀ : |(n:ℝ)-↑(X/m:ℕ)| ≤ 2+B+(ℓ:ℝ)*X/(M:ℝ)^2)
    (ht : t < ℓ) (ha : a ≤ A) (hb : b ≤ B) :
    |(↑((m+t+a)*(n+b)):ℝ) - ↑(m*n+t*(X/m)+a*(X/m)+b*m)| ≤ drift X M A B ℓ := by
  have hh : (t:ℝ)+a ≤ ℓ+(A:ℝ) := by exact_mod_cast (show t+a ≤ ℓ+A by omega)
  push_cast
  rw [show ((m:ℝ)+t+a)*(n+b)-(m*n+t*↑(X/m:ℕ)+a*↑(X/m:ℕ)+b*m) =
    ((t:ℝ)+a)*(n-↑(X/m:ℕ))+b*(t+a) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)+a),
    abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)*(t+a))]
  unfold drift
  exact add_le_add (mul_le_mul hh h₀ (abs_nonneg _) (by positivity))
    (mul_le_mul (Nat.cast_le.mpr hb) hh (by positivity) (by positivity))

theorem Window.product_eq (h : Window X H g F L) (m n : ℕ) :
    productWeight X H g m n = g (m*n) := by
  unfold productWeight
  split
  · rfl
  · exact (h.zero_of_out (by assumption)).symm

theorem Window.freeze_move (h : Window X H g F L)
    (hM : 1 ≤ M) (hm : M ≤ m) (hB : 2*H/M ≤ B) (ht : t < ℓ) (ha : a ≤ A) (hb : b ≤ B)
    (hmem : (m+t)*n ∈ Icc (X-H) (X+H) ∨ m*n+t*(X/m) ∈ Icc (X-H) (X+H)) :
    |box (productWeight X H g) (m+t) (m+t+a) n (n+b) -
      four g (m*n+t*(X/m)) (a*(X/m)) (b*m)| ≤ variation F L * drift X M A B ℓ := by
  have h₀ : |(n:ℝ)-↑(X/m:ℕ)| ≤ 2+B+(ℓ:ℝ)*X/(M:ℝ)^2 := by
    rcases hmem with hx | hx
    · apply near_column hM hm hB ht (Nat.le_add_right m t) hx
      push_cast
      ring
    · apply near_column hM hm hB ht (le_refl m) hx
      push_cast
      ring
  simp only [box, h.product_eq, four]
  apply h.corner_move
  · simpa using corner_distance h₀ ht (Nat.zero_le A) (Nat.zero_le B)
  · simpa using corner_distance h₀ ht ha (Nat.zero_le B)
  · simpa using corner_distance h₀ ht (Nat.zero_le A) hb
  · exact corner_distance h₀ ht ha hb

private lemma shift_move (hM : 1 ≤ M) (hm : M ≤ m) (ht : t < ℓ)
    (ha : a ≤ A) (hb : b ≤ B) :
    |(↑(a*(X/m)):ℝ) - ↑(a*X/(m+t))| + |(↑(b*m):ℝ) - ↑(b*(m+t))| ≤ drift X M A B ℓ := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hmp := hM'.trans_le hm'
  have hmp' : 0 < (m:ℝ) + t := by positivity
  have hmt : 0 < m+t := by omega
  have ha' : (a:ℝ) ≤ A := by exact_mod_cast ha
  have ht' : (t:ℝ) ≤ ℓ := by exact_mod_cast ht.le
  let u := (↑(a*X/(m+t)):ℝ)
  let v := (a:ℝ)*↑(X/m:ℕ)
  have hv : v ≤ (a:ℝ)*X/m := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg _)
  have hu : (a:ℝ)*X/(m+t) ≤ u+1 := by
    simpa only [Nat.cast_add, Nat.cast_mul] using quotient_upper (a*X) hmt
  have hgap : (a:ℝ)*X/m - a*X/(m+t) ≤ A*((ℓ:ℝ)*X/(M:ℝ)^2) := by
    rw [show (a:ℝ)*X/m - a*X/(m+t) = a*(t*X/(m*(m+t):ℝ)) by field_simp; ring, sq]
    gcongr
    linarith
  have hu' : u ≤ v + a := by
    calc
      _ ≤ (a:ℝ)*X/(m+t) := by
        simpa only [Nat.cast_add, Nat.cast_mul] using
          (Nat.cast_div_le (α := ℝ) (m := a*X) (n := m+t))
      _ ≤ a*(X/m:ℝ) := by rw [← mul_div_assoc]; gcongr; linarith
      _ ≤ a*(↑(X/m:ℕ)+(1:ℝ)) := mul_le_mul_of_nonneg_left
        (quotient_upper X (hM.trans hm)) (Nat.cast_nonneg _)
      _ = _ := by unfold v; ring
  have hd : |v-u| ≤ A+1+(A:ℝ)*((ℓ:ℝ)*X/(M:ℝ)^2) := by
    have hpos : 0 ≤ (A:ℝ)*((ℓ:ℝ)*X/(M:ℝ)^2) := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α := ℝ) A]⟩
  rw [Nat.cast_mul, Nat.cast_mul b, Nat.cast_mul b, Nat.cast_add,
    show (b:ℝ)*m-b*(m+t) = -(b*t:ℝ) by ring, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)*t)]
  apply (add_le_add hd (mul_le_mul (Nat.cast_le.mpr hb) ht' (by positivity) (by positivity))).trans
  have hℓ : (1:ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  unfold drift
  have hpos : 0 ≤ (ℓ:ℝ)*X/(M:ℝ)^2 := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B,
    Nat.cast_nonneg (α := ℝ) ℓ, mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) hpos,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (Nat.cast_nonneg (α := ℝ) B)]

def cellMean (X H : ℕ) (g : ℕ → ℝ) (a b m : ℕ) :=
  (m:ℝ)⁻¹ * plainCorr X H g (a*(X/m)) (b*m)

theorem Window.thaw_error (h : Window X H g F L) (hM : 1 ≤ M) (hm : M ≤ m)
    (ht : t < ℓ) (ha : a ≤ A) (hb : b ≤ B) :
    |cellMean X H g a b m - meanRow X H g a b (m+t)| ≤
      (2*(H:ℝ)+1) * (variation F L * drift X M A B ℓ / M + F^4 * ℓ / (M:ℝ)^2) := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hmp := hM'.trans_le hm'
  have ht' : (t:ℝ) ≤ ℓ := by exact_mod_cast ht.le
  have hweight : |(m:ℝ)⁻¹ - (↑(m+t:ℕ):ℝ)⁻¹| ≤ ℓ/(M:ℝ)^2 := by
    rw [Nat.cast_add, show (m:ℝ)⁻¹-(m+t:ℝ)⁻¹ = t/(m*(m+t):ℝ) by field_simp; ring,
      abs_of_nonneg (by positivity : 0 ≤ t/(m*(m+t):ℝ)), sq]
    gcongr
    linarith
  have hmove := h.corr_move (shift_move (X := X) hM hm ht ha hb)
  have hc := h.corr_bound (a*X/(m+t)) (b*(m+t))
  rw [cellMean,meanRow]
  apply (abs_sub_le _ ((m:ℝ)⁻¹ * plainCorr X H g (a*X/(m+t)) (b*(m+t))) _).trans
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hmp)]
  apply (add_le_add
    (mul_le_mul (inv_anti₀ hM' hm') hmove (abs_nonneg _) (by positivity))
    (mul_le_mul hweight hc (abs_nonneg _) (by positivity))).trans_eq
  ring

end PrimeReduction.Lattice
end
end

/- ## CellResidues -/
section
/-
# The periodic function on a lattice cell

The arithmetic progression in the residue variable has an integer step.
Its average will be estimated by a finite Fourier polynomial.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

variable {X H M A B ℓ m n t a b u v : ℕ} {g : ℕ → ℝ} {F L : ℝ}

private lemma support_card {s : Finset ℕ} {y : ℕ → ℕ} (hX : H < X) (hM : 1 ≤ M)
    (hB : 2*H/M ≤ B) (hy : ∀ i ∈ s, y i ∈ Icc (X-H) (X+H))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → y i + M ≤ y j) : s.card ≤ B+1 := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hc := separated_count (s := s) (f := fun i => (y i:ℝ)) hM'
    (by exact_mod_cast (by omega : X-H ≤ X+H) : (↑(X-H):ℝ) ≤ ↑(X+H:ℕ))
    (fun i hi => ⟨Nat.cast_le.mpr (mem_Icc.mp (hy i hi)).1,
      Nat.cast_le.mpr (mem_Icc.mp (hy i hi)).2⟩)
    (fun i hi j hj hij => by exact_mod_cast hsep i hi j hj hij)
  rw [Nat.cast_add, Nat.cast_sub hX.le, show (X:ℝ)+H-(X-H) = 2*H by ring] at hc
  have hb := (div_lt_iff₀ hM').mpr (span_lt hM hB)
  have : (s.card:ℝ) < (B:ℝ)+2 := by linarith
  have : s.card < B+2 := by exact_mod_cast this
  omega

/-- Periodization by summing each residue class. -/
def residue (X H : ℕ) (g : ℕ → ℝ) (u v : ℕ) {m : ℕ} (r : ZMod m) :=
  ∑ x ∈ Icc (X-H) (X+H) with ((x:ℕ):ZMod m) = r, four g x u v

theorem residue_total [NeZero m] (X H : ℕ) (g : ℕ → ℝ) (u v : ℕ) :
    ∑ r : ZMod m, residue X H g u v r = plainCorr X H g u v := by
  simp only [residue, sum_filter]
  rw [sum_comm]
  simp [plainCorr]

private lemma residue_gap {i j : ℕ} (r : ZMod m)
    (hi : (i:ZMod m) = r) (hj : (j:ZMod m) = r) (hij : i < j) : i + m ≤ j := by
  have hd : m ∣ j-i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hij.le, hi, hj, sub_self]
  have := Nat.le_of_dvd (by omega : 0 < j-i) hd
  omega

theorem Window.residue_step (h : Window X H g F L) (hM : 1 ≤ M) (hm : M ≤ m)
    (hB : 2*H/M ≤ B) (u v : ℕ) (r : ZMod m) :
    |residue X H g u v (r+1) - residue X H g u v r| ≤
      2*((B:ℝ)+1) * variation F L := by
  let S := (Icc (X-H) (X+H)).filter fun x : ℕ => (x:ZMod m) = r
  let T := (Icc (X-H-1) (X+H-1)).filter fun x : ℕ => (x:ZMod m) = r
  have hX := h.sep
  have hs : S.card ≤ B+1 := by
    apply support_card (y := id) hX hM hB (fun _ hx => (mem_filter.mp hx).1)
    intro i hi j hj hij
    have h₀ := residue_gap r (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij
    simp only [id]
    omega
  have ht : T.card ≤ B+1 := by
    apply support_card (y := fun x => x+1) hX hM hB
    · intro i hi
      have := mem_Icc.mp (mem_filter.mp hi).1
      rw [mem_Icc]
      omega
    · intro i hi j hj hij
      have h₀ := residue_gap r (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij
      omega
  have he₀ : residue X H g u v r = ∑ x ∈ S ∪ T, four g x u v := by
    apply sum_subset subset_union_left
    intro x hx hxs
    have hr := (mem_filter.mp ((mem_union.mp hx).resolve_left hxs)).2
    have hz := h.zero_of_out (x := x) (fun hmem => hxs (mem_filter.mpr ⟨hmem,hr⟩))
    simp [four,hz]
  have he₁ : residue X H g u v (r+1) = ∑ x ∈ S ∪ T, four g (x+1) u v := by
    calc
      _ = ∑ x ∈ T, four g (x+1) u v := by
        rw [residue]
        symm
        refine sum_bij' (fun x _ => x+1) (fun x _ => x-1) ?_ ?_ ?_ ?_ ?_
        · intro i hi
          obtain ⟨hi',hr⟩ := mem_filter.mp hi
          have := mem_Icc.mp hi'
          exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), by rw [Nat.cast_add, Nat.cast_one, hr]⟩
        · intro i hi
          obtain ⟨hi',hr⟩ := mem_filter.mp hi
          have := mem_Icc.mp hi'
          refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩
          rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, hr, add_sub_cancel_right]
        · intro i _; omega
        · intro i hi
          have := mem_Icc.mp (mem_filter.mp hi).1
          omega
        · intros; rfl
      _ = _ := by
        apply sum_subset subset_union_right
        intro x hx hxt
        have hr := (mem_filter.mp ((mem_union.mp hx).resolve_right hxt)).2
        have hz : g (x+1) = 0 := by
          apply h.zero_of_out
          intro hmem
          rw [mem_Icc] at hmem
          exact hxt (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hr⟩)
        simp [four,hz]
  rw [he₀,he₁, ← sum_sub_distrib]
  apply (abs_sum_card (fun x _ => h.four_step x u v)).trans
  have hc : (S ∪ T).card ≤ 2*(B+1) := (card_union_le _ _).trans (by omega)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.var_nonneg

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

def fejerK (K : ℕ) (r : ZMod N) : ℂ :=
  ∑ h ∈ range K, ∑ l ∈ range K, ZMod.stdAddChar (((h:ZMod N)-(l:ZMod N))*r)

theorem fejer_mass (hK : K ≤ N) :
    ∑ r : ZMod N, fejerK K r = (N:ℂ)*K := by
  have hz {h l : ℕ} (hh : h < K) (hl : l < K) (hne : h ≠ l) :
      (∑ r : ZMod N, ZMod.stdAddChar (((h:ZMod N)-(l:ZMod N))*r)) = 0 := by
    have hne' : (h:ZMod N) - (l:ZMod N) ≠ 0 := by
      intro he
      have he' := congrArg ZMod.val (sub_eq_zero.mp he)
      rw [ZMod.val_natCast_of_lt (hh.trans_le hK), ZMod.val_natCast_of_lt (hl.trans_le hK)] at he'
      exact hne he'
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hne')
  rw [show (N:ℂ)*K = ∑ _ ∈ range K, (N:ℂ) by simp [mul_comm]]
  unfold fejerK
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_comm, sum_eq_single_of_mem h hh (fun l hl hne =>
    hz (mem_range.mp hh) (mem_range.mp hl) (Ne.symm hne))]
  simp [AddChar.map_zero_eq_one]

theorem fejer_norm (K : ℕ) (r : ZMod N) :
    ‖fejerK K r‖ = ‖∑ h ∈ range K, ZMod.stdAddChar r ^ h‖ ^ 2 := by
  have he : fejerK K r = (∑ h ∈ range K, ZMod.stdAddChar r ^ h) *
      conj (∑ l ∈ range K, ZMod.stdAddChar r ^ l) := by
    unfold fejerK
    rw [sum_comm]
    simp only [map_sum, sum_mul, mul_sum, ← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul, conj_stdAddChar, ← AddChar.map_add_eq_mul, sub_mul, ← sub_eq_add_neg]
  rw [he, norm_mul, Complex.norm_conj, sq]

theorem fejer_decay (K : ℕ) (r : ZMod N) :
    ‖fejerK K r‖ * |(r.valMinAbs:ℝ)| ≤
      ((N:ℝ)^2/4) * |(r.valMinAbs:ℝ)|⁻¹ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha := abs_nonneg (r.valMinAbs:ℝ)
  rcases ha.eq_or_lt with h0|h0
  · simp [← h0]
  have hb := mul_le_mul_of_nonneg_left (chord_centered r)
    (norm_nonneg (∑ h ∈ range K, ZMod.stdAddChar r ^ h))
  rw [← norm_mul, geom_sum_mul] at hb
  have hd := hb.trans (norm_sub_le _ _)
  rw [norm_pow, norm_stdAddChar, one_pow, norm_one, ← mul_div_assoc, div_le_iff₀ hn] at hd
  have he : ‖∑ h ∈ range K, ZMod.stdAddChar r ^ h‖ * |(r.valMinAbs:ℝ)| ≤ (N:ℝ)/2 := by
    linarith
  rw [fejer_norm, ← div_eq_mul_inv, le_div_iff₀ h0, mul_assoc, ← sq, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (by ring)

theorem sum_injective_nat {ι : Type} {s : Finset ι} {t : Finset ℕ} {f : ℕ → ℝ}
    (φ : ι → ℕ) (hφ : ∀ r ∈ s, φ r ∈ t) (hi : Set.InjOn φ s)
    (hf : ∀ j ∈ t, 0 ≤ f j) : ∑ r ∈ s, f (φ r) ≤ ∑ j ∈ t, f j := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hφ) (fun j hj _ => hf j hj)

omit [NeZero N] in
private lemma center_cast (r : ZMod N) :
    (r.valMinAbs.natAbs:ℝ) = |(r.valMinAbs:ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma center_side {s : Finset (ZMod N)} (hn : N ≤ 2*X+2)
    (hs : ∀ r ∈ s, ∀ u ∈ s, r.valMinAbs.natAbs = u.valMinAbs.natAbs → r.valMinAbs = u.valMinAbs) :
    ∑ r ∈ s, |(r.valMinAbs:ℝ)|⁻¹ ≤ logScale X := by
  let φ (r : ZMod N) := r.valMinAbs.natAbs
  have hi : Set.InjOn φ s := fun r hr u hu h => ZMod.valMinAbs_inj.mp (hs r hr u hu h)
  have hφ (r : ZMod N) (_ : r ∈ s) : φ r ∈ insert 0 (Icc 1 N) := by
    unfold φ
    have := r.natAbs_valMinAbs_le
    rw [mem_insert, mem_Icc]
    omega
  have he := sum_injective_nat (f := fun j => (j:ℝ)⁻¹) φ hφ hi (fun j _ => by positivity)
  simp only [φ, center_cast, sum_insert (show 0 ∉ Icc 1 N by simp), Nat.cast_zero,
    inv_zero, zero_add] at he
  exact he.trans (sum_reciprocals hn)

theorem center_harmonic (hn : N ≤ 2*X+2) :
    ∑ r : ZMod N, |(r.valMinAbs:ℝ)|⁻¹ ≤ 2*logScale X := by
  rw [← sum_filter_add_sum_filter_not univ (fun r : ZMod N => 0 ≤ r.valMinAbs), two_mul]
  apply add_le_add <;> apply center_side hn <;> intro r hr u hu he <;>
    simp only [mem_filter] at hr hu <;> omega

omit [NeZero N] in
private lemma cyclic_step (hd : ∀ t, ‖diff P t‖ ≤ V) (x : ZMod N) (j : ℕ) :
    ‖P (x+(j:ZMod N)) - P x‖ ≤ (j:ℝ)*V := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc, Nat.cast_succ, add_mul, one_mul, add_comm (_*V)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P (x+(j:ZMod N))) _).trans
      (add_le_add (hd _) ih)

omit [NeZero N] in
theorem cyclic_move (hd : ∀ t, ‖diff P t‖ ≤ V) (x r : ZMod N) :
    ‖P (x-r) - P x‖ ≤ |(r.valMinAbs:ℝ)| * V := by
  rw [← center_cast]
  rcases Int.natAbs_eq r.valMinAbs with he|he
  · have h : r = (r.valMinAbs.natAbs:ZMod N) := by
      simpa only [ZMod.coe_valMinAbs, Int.cast_natCast] using congrArg (Int.cast (R := ZMod N)) he
    rw [norm_sub_rev]
    simpa only [← h, sub_add_cancel] using cyclic_step hd (x-r) r.valMinAbs.natAbs
  · have h : r = -(r.valMinAbs.natAbs:ZMod N) := by
      simpa only [ZMod.coe_valMinAbs, Int.cast_natCast, Int.cast_neg] using
        congrArg (Int.cast (R := ZMod N)) he
    rw [sub_eq_add_neg x r, show -r = (r.valMinAbs.natAbs:ZMod N) by rw [neg_eq_iff_eq_neg]; exact h]
    exact cyclic_step hd x _

def fejerPoly (K : ℕ) (P : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  (K:ℂ)⁻¹ * ∑ h ∈ range K, ∑ l ∈ range K,
    ZMod.stdAddChar (((h:ZMod N)-(l:ZMod N))*x) * hat P ((h:ZMod N)-(l:ZMod N))

private lemma translate_hat (k x : ZMod N) :
    ∑ r : ZMod N, ZMod.stdAddChar (k*r)*P (x-r) =
      (N:ℂ)*(ZMod.stdAddChar (k*x)*hat P k) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [hat_apply, mul_left_comm (N:ℂ), mul_inv_cancel_left₀ hn, mul_sum]
  apply Fintype.sum_equiv (Equiv.subLeft x)
  intro r
  change _ = ZMod.stdAddChar (k*x) * (ZMod.stdAddChar (-((x-r)*k)) * P (x-r))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, show k*x + -((x-r)*k) = k*r by ring]

theorem fejer_error_eq (hK : 1 ≤ K) (hKN : K ≤ N) (x : ZMod N) :
    ∑ r : ZMod N, fejerK K r * (P (x-r) - P x) =
      (N:ℂ)*K * (fejerPoly K P x - P x) := by
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, fejer_mass hKN]
  congr 1
  rw [fejerPoly, mul_assoc, mul_inv_cancel_left₀ hk]
  simp only [fejerK, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun l _ => translate_hat _ _

theorem fejer_error (hK : 1 ≤ K) (hKN : K ≤ N) (hn : N ≤ 2*X+2)
    (hd : ∀ t, ‖diff P t‖ ≤ V) (x : ZMod N) :
    ‖P x - fejerPoly K P x‖ ≤ N * V * logScale X / K := by
  have hV : 0 ≤ V := (norm_nonneg _).trans (hd 0)
  have hp := logScale_pos X
  have hn' : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  rw [norm_sub_rev]
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)*K by positivity)
  calc
    _ = ‖∑ r : ZMod N, fejerK K r * (P (x-r) - P x)‖ := by
      rw [fejer_error_eq hK hKN, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    _ ≤ ∑ r : ZMod N, ‖fejerK K r * (P (x-r) - P x)‖ := norm_sum_le _ _
    _ ≤ ∑ r : ZMod N, ((N:ℝ)^2/4)*|(r.valMinAbs:ℝ)|⁻¹*V := by
      refine sum_le_sum fun r _ => ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (cyclic_move hd x r) (norm_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (fejer_decay K r) hV)
    _ ≤ ((N:ℝ)^2/4)*(2*logScale X)*V := by
      rw [← sum_mul, ← mul_sum]
      gcongr
      exact center_harmonic hn
    _ ≤ _ := by
      field_simp
      nlinarith [show (0:ℝ) ≤ N^2 * V * logScale X by positivity]

end PrimeReduction.Lattice
end
end

/- ## FejerAverage -/
section
/-
# Sampling a periodic function on a short arithmetic progression

The mean is the zero Fourier coefficient. Positive and negative
off-diagonal Fejér frequencies use the same real geometric sum bound.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

variable {N : ℕ} [NeZero N] {X K ℓ n h l j : ℕ} {P : ZMod N → ℂ} {V : ℝ}

def geom (ℓ : ℕ) (θ : ℝ) : ℝ := ‖∑ t ∈ range ℓ, phase ((t:ℝ)*θ)‖

theorem geom_nonneg (ℓ : ℕ) (θ : ℝ) : 0 ≤ geom ℓ θ := norm_nonneg _

private lemma sign_char {j : ℕ} {k : ZMod N} (hs : k = (j:ZMod N) ∨ k = -(j:ZMod N)) :
    ‖ZMod.stdAddChar k - 1‖ = ‖phase ((j:ℝ)/N) - 1‖ ∧
    ‖∑ t ∈ range ℓ, ZMod.stdAddChar (k*((t:ZMod N)*(n:ZMod N)))‖ =
      geom ℓ ((j:ℝ)*n/N) := by
  have he : ∑ t ∈ range ℓ, ZMod.stdAddChar ((j:ZMod N)*((t:ZMod N)*(n:ZMod N))) =
      ∑ t ∈ range ℓ, phase ((t:ℝ)*((j:ℝ)*n/N)) := by
    refine sum_congr rfl fun t _ => ?_
    rw [← Nat.cast_mul, ← Nat.cast_mul, stdAddChar_nat]
    push_cast
    congr 1
    ring
  rcases hs with rfl|rfl
  · rw [stdAddChar_nat, he]; exact ⟨rfl,rfl⟩
  · simp only [neg_mul, ← conj_stdAddChar, ← map_sum, he, stdAddChar_nat,
      Complex.norm_conj, geom]
    simpa using Complex.norm_conj (phase ((j:ℝ)/N) - 1)

private lemma small_mode {k : ZMod N} (hs : k = (j:ZMod N) ∨ k = -(j:ZMod N))
    (hj : 1 ≤ j) (hk : 2*j ≤ N) (hd : ∀ t, ‖diff P t‖ ≤ V) (ℓ n : ℕ) :
    ‖∑ t ∈ range ℓ, ZMod.stdAddChar (k*((t:ZMod N)*(n:ZMod N))) * hat P k‖ ≤
      (N:ℝ)*V/2 * ((j:ℝ)⁻¹ * geom ℓ ((j:ℝ)*n/N)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  obtain ⟨he,he'⟩ := sign_char (n := n) (ℓ := ℓ) hs
  have hθ : |(j:ℝ)/N| ≤ 1/2 := by
    rw [abs_of_pos (by positivity : 0 < (j:ℝ)/N), div_le_iff₀ hn]
    linarith [show 2*(j:ℝ) ≤ N by exact_mod_cast hk]
  have hlo : 2*((j:ℝ)/N) ≤ ‖ZMod.stdAddChar k - 1‖ := by
    rw [he]
    apply le_trans _ (le_norm_phase_sub_one hθ)
    rw [abs_of_pos (by positivity : 0 < (j:ℝ)/N)]
    gcongr
    norm_num
  have hhi : ∑ t : ZMod N, ‖diff P t‖ ≤ (N:ℝ)*V := by
    simpa only [nsmul_eq_mul, card_univ, ZMod.card] using
      sum_le_card_nsmul univ (fun t => ‖diff P t‖) V (fun t _ => hd t)
  have hb := (mul_le_mul_of_nonneg_right hlo (norm_nonneg (hat P k))).trans
    ((variation_bound P k).trans (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hn.le)))
  rw [inv_mul_cancel_left₀ hn.ne'] at hb
  have hm : ‖hat P k‖ ≤ (N:ℝ)*V/2 * (j:ℝ)⁻¹ := by
    field_simp at hb ⊢
    linarith
  rw [← sum_mul, norm_mul, he', mul_comm, ← mul_assoc ((N:ℝ)*V/2)]
  exact mul_le_mul_of_nonneg_right hm (geom_nonneg _ _)

private lemma diff_sums {G : ℕ → ℝ} (hG : ∀ j, 0 ≤ G j) (hz : G 0 = 0) (hh : h < K) :
    (∑ l ∈ range K, (G (h-l) + G (l-h))) ≤ 2 * ∑ j ∈ Icc 1 K, G j := by
  have hp : ∑ j ∈ insert 0 (Icc 1 K), G j = ∑ j ∈ Icc 1 K, G j := by
    rw [sum_insert (by simp), hz, zero_add]
  rw [sum_add_distrib, two_mul, ← hp]
  apply add_le_add
  · rw [← sum_filter_of_ne (p := fun l => l < h)]
    · exact sum_injective_nat (fun l => h-l)
        (fun l hl => by simp only [mem_filter, mem_range] at hl
                        rw [mem_insert, mem_Icc]; omega)
        (fun l hl m hm he => by simp only [mem_coe, mem_filter] at hl hm; dsimp at he; omega)
        (fun j _ => hG j)
    · intro l _ hne
      by_contra! hfalse
      exact hne (by rw [Nat.sub_eq_zero_of_le hfalse, hz])
  · rw [← sum_filter_of_ne (p := fun l => h < l)]
    · exact sum_injective_nat (fun l => l-h)
        (fun l hl => by simp only [mem_filter, mem_range] at hl
                        rw [mem_insert, mem_Icc]; omega)
        (fun l hl m hm he => by simp only [mem_coe, mem_filter] at hl hm; dsimp at he; omega)
        (fun j _ => hG j)
    · intro l _ hne
      by_contra! hfalse
      exact hne (by rw [Nat.sub_eq_zero_of_le hfalse, hz])

private def fejerEntry (P : ZMod N → ℂ) (h l : ℕ) (x : ZMod N) : ℂ :=
  ZMod.stdAddChar (((h:ZMod N)-(l:ZMod N))*x) * hat P ((h:ZMod N)-(l:ZMod N))
    - if h = l then hat P 0 else 0

private lemma offdiag_eq (hK : 1 ≤ K) (P : ZMod N → ℂ) (x : ZMod N) :
    fejerPoly K P x - hat P 0 =
      (K:ℂ)⁻¹ * ∑ h ∈ range K, ∑ l ∈ range K, fejerEntry P h l x := by
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have he : ∑ h ∈ range K, ∑ l ∈ range K, (if h = l then hat P 0 else 0) =
      (K:ℂ)*hat P 0 := by
    simp [sum_ite_eq, sum_ite_of_true]
  simp only [fejerPoly, fejerEntry, sum_sub_distrib, he, mul_sub, inv_mul_cancel_left₀ hk]

private lemma fejer_pair (hh : h < K) (hl : l < K) (hKN : 2*K ≤ N)
    (hd : ∀ t, ‖diff P t‖ ≤ V) (ℓ n : ℕ) :
    ‖∑ t ∈ range ℓ, fejerEntry P h l ((t:ZMod N)*(n:ZMod N))‖ ≤
      (N:ℝ)*V/2 * (((h-l:ℕ):ℝ)⁻¹ * geom ℓ (((h-l:ℕ):ℝ)*n/N) +
                    ((l-h:ℕ):ℝ)⁻¹ * geom ℓ (((l-h:ℕ):ℝ)*n/N)) := by
  rcases lt_trichotomy l h with hlt|rfl|hgt
  · simp only [fejerEntry, if_neg (ne_of_gt hlt), sub_zero, Nat.sub_eq_zero_of_le hlt.le,
      Nat.cast_zero, inv_zero, zero_mul, add_zero]
    exact small_mode (j := h-l) (.inl (Nat.cast_sub hlt.le).symm) (by omega) (by omega) hd ℓ n
  · simp [fejerEntry, AddChar.map_zero_eq_one]
  · simp only [fejerEntry, if_neg (ne_of_lt hgt), sub_zero, Nat.sub_eq_zero_of_le hgt.le,
      Nat.cast_zero, inv_zero, zero_mul, zero_add]
    exact small_mode (j := l-h) (.inr (by rw [Nat.cast_sub hgt.le, neg_sub]))
      (by omega) (by omega) hd ℓ n

private lemma fejer_progression (hK : 1 ≤ K) (hKN : 2*K ≤ N)
    (hd : ∀ t, ‖diff P t‖ ≤ V) (ℓ n : ℕ) :
    ‖∑ t ∈ range ℓ, (fejerPoly K P ((t:ZMod N)*(n:ZMod N)) - hat P 0)‖ ≤
      N*V * ∑ j ∈ Icc 1 K, (j:ℝ)⁻¹ * geom ℓ ((j:ℝ)*n/N) := by
  let G (j : ℕ) := (j:ℝ)⁻¹ * geom ℓ ((j:ℝ)*n/N)
  have hG (j : ℕ) : 0 ≤ G j := mul_nonneg (by positivity) (geom_nonneg _ _)
  have hz : G 0 = 0 := by simp [G]
  have hV : 0 ≤ V := (norm_nonneg _).trans (hd 0)
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  simp only [offdiag_eq hK, ← mul_sum]
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hk, sum_comm]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul]
  refine le_trans (sum_le_card_nsmul _ _ (N*V * ∑ j ∈ Icc 1 K, G j) ?_) ?_
  case refine_2 => rw [card_range]
  intro h hh
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum (fun l hl =>
    fejer_pair (mem_range.mp hh) (mem_range.mp hl) hKN hd ℓ n))
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (diff_sums hG hz (mem_range.mp hh))
    (by positivity : 0 ≤ (N:ℝ)*V/2)).trans_eq (by unfold G; ring)

theorem progression_mean (hK : 1 ≤ K) (hKN : 2*K ≤ N) (hn : N ≤ 2*X+2)
    (hd : ∀ t, ‖diff P t‖ ≤ V) (ℓ n : ℕ) :
    ‖∑ t ∈ range ℓ, (P ((t:ZMod N)*(n:ZMod N)) - hat P 0)‖ ≤
      N*V * ((ℓ:ℝ)*logScale X/K + ∑ j ∈ Icc 1 K, (j:ℝ)⁻¹ * geom ℓ ((j:ℝ)*n/N)) := by
  have he (x : ZMod N) : P x - hat P 0 =
      (P x - fejerPoly K P x) + (fejerPoly K P x - hat P 0) := by ring
  simp only [he, sum_add_distrib]
  rw [mul_add]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (fejer_progression hK hKN hd ℓ n)
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_card_nsmul (range ℓ) _ _ (fun t _ =>
    fejer_error hK (by omega : K ≤ N) hn hd ((t:ZMod N)*(n:ZMod N))))
  rw [card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end PrimeReduction.Lattice
end
end

/- ## GeometricAverage -/
section
/-
# Geometric sums over perturbed, separated frequencies

A partition by distance from the nearest integer accounts for all
frequencies, including ones at integers. The perturbation is allowed
to be as large as the inverse length of the geometric sums.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

variable {X ℓ b : ℕ} {θ P d : ℝ}

private def shell (ℓ : ℕ) (θ : ℝ) := ⌊(ℓ:ℝ) * gap θ⌋₊ + 1

private lemma shell_mem (hℓ : 1 ≤ ℓ) (θ : ℝ) : shell ℓ θ ∈ Icc 1 ℓ := by
  rw [mem_Icc, shell]
  refine ⟨by omega, ?_⟩
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  exact (Nat.floor_lt (mul_nonneg hp.le (gap_nonneg _))).mpr
    (by nlinarith [gap_le_half θ])

private lemma shell_size (hb : shell ℓ θ = b) :
    (b:ℝ)-1 ≤ (ℓ:ℝ)*gap θ ∧ (ℓ:ℝ)*gap θ ≤ b := by
  subst b
  unfold shell
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  exact ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _)), (Nat.lt_floor_add_one _).le⟩

private lemma geom_on_shell (hb : shell ℓ θ = b) :
    geom ℓ θ ≤ 2*ℓ*(b:ℝ)⁻¹ := by
  have hbp : 1 ≤ b := by rw [← hb, shell]; omega
  have hp : (0:ℝ) < b := by exact_mod_cast hbp
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  by_cases h : b = 1
  · have he : geom ℓ θ ≤ (ℓ:ℝ) := by
      unfold geom
      exact (norm_sum_le _ _).trans_eq (by simp)
    rw [h, Nat.cast_one, mul_one]
    exact he.trans (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
  have he : geom ℓ θ * (2*gap θ) ≤ 1 := by
    simpa only [Nat.Ico_zero_eq_range, geom] using geom_interval 0 ℓ θ
  have hm : (b:ℝ) ≤ (2*gap θ)*ℓ := by
    linarith [(shell_size hb).1, show 2 ≤ (b:ℝ) by exact_mod_cast (by omega : 2 ≤ b)]
  apply (mul_le_mul_of_nonneg_left hm (geom_nonneg _ _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he.trans (by norm_num : (1:ℝ) ≤ 2)) (by positivity)

private lemma shell_gap {x : ℝ} (hℓ : 1 ≤ ℓ) (hb : shell ℓ θ = b)
    (hx : |θ - x| ≤ 1/(ℓ:ℝ)) :
    (0 ≤ θ - round θ → gap ((b:ℝ)/ℓ - x) ≤ 2/(ℓ:ℝ)) ∧
    (¬0 ≤ θ - round θ → gap (-((b:ℝ)/ℓ) - x) ≤ 2/(ℓ:ℝ)) := by
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hm : ((b:ℝ)-1)/ℓ ≤ gap θ := (div_le_iff₀' hp).mpr (shell_size hb).1
  have hn : gap θ ≤ (b:ℝ)/ℓ := (le_div_iff₀' hp).mpr (shell_size hb).2
  rw [sub_div] at hm
  rw [abs_le] at hx
  have he : (2:ℝ)/ℓ = 1/ℓ + 1/ℓ := by ring
  constructor <;> intro hs <;> apply (gap_le _ (-round θ)).trans <;> rw [Int.cast_neg, abs_le]
  · rw [gap, abs_of_nonneg hs] at hm hn
    constructor <;> linarith
  · rw [gap, abs_of_neg (lt_of_not_ge hs)] at hm hn
    constructor <;> linarith

variable {ι : Type} [LinearOrder ι] {s : Finset ι} {f y : ι → ℝ}

private lemma perturbed_count (hℓ : 1 ≤ ℓ) (hd : 0 < d) (hP : 1/2 ≤ P)
    (hdℓ : (ℓ:ℝ)*d ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ P)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i < j → f j + d ≤ f i)
    (hy : ∀ i ∈ s, |y i - f i| ≤ 1/(ℓ:ℝ)) (b : ℕ) :
    ((s.filter fun i => shell ℓ (y i) = b).card:ℝ) ≤ 50 * P / (ℓ*d) := by
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hw (t : Finset ι) (ht : t ⊆ s) (a : ℝ)
      (ha : ∀ i ∈ t, gap (a - f i) ≤ 2 / (ℓ:ℝ)) :
      (t.card:ℝ) ≤ 25 * P / (ℓ*d) := by
    have he := near_integer_count (L := a - P) (R := a) hd
      (show 0 ≤ 2/(ℓ:ℝ) by positivity) (by linarith)
      (fun i hi => by obtain ⟨hu,hv⟩ := hf i (ht hi); exact ⟨by linarith, by linarith⟩)
      (fun i hi j hj hij => by linarith [hs i (ht hi) j (ht hj) hij]) ha
    apply he.trans
    have h₁ : a - (a-P) + 2 ≤ 5*P := by linarith
    have h₂ : 1 + 2*(2/(ℓ:ℝ))/d ≤ 5/(ℓ*d) := by field_simp; linarith
    have h₃ : 0 ≤ P := by linarith
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)
  let t := s.filter fun i => shell ℓ (y i) = b
  let p := fun i => 0 ≤ y i - round (y i)
  have hu := hw (t.filter p)
    ((filter_subset _ _).trans (filter_subset _ _)) ((b:ℝ)/ℓ) (by
      intro i hi
      obtain ⟨hi,hs'⟩ := mem_filter.mp hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact (shell_gap hℓ hb (hy i hi)).1 hs')
  have hv := hw (t.filter fun i => ¬p i)
    ((filter_subset _ _).trans (filter_subset _ _)) (-((b:ℝ)/ℓ)) (by
      intro i hi
      obtain ⟨hi,hs'⟩ := mem_filter.mp hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact (shell_gap hℓ hb (hy i hi)).2 hs')
  change (t.card:ℝ) ≤ _
  rw [← card_filter_add_card_filter_not p, Nat.cast_add]
  exact (add_le_add hu hv).trans_eq (by ring)

theorem geom_perturbed (hℓ : 1 ≤ ℓ) (hℓX : ℓ ≤ 2*X+2) (hd : 0 < d) (hP : 1/2 ≤ P)
    (hdℓ : (ℓ:ℝ)*d ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ P)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i < j → f j + d ≤ f i)
    (hy : ∀ i ∈ s, |y i - f i| ≤ 1/(ℓ:ℝ)) :
    ∑ i ∈ s, geom ℓ (y i) ≤ 100*P/d * logScale X := by
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hP' : 0 < P := by linarith
  have hm (i : ι) (_ : i ∈ s) : shell ℓ (y i) ∈ Icc 1 ℓ := shell_mem hℓ _
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_reciprocals hℓX)
    (show 0 ≤ 100*P/d by positivity))
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  apply le_trans (sum_le_card_nsmul _ _ (2*ℓ*(b:ℝ)⁻¹) (fun i hi =>
    geom_on_shell (mem_filter.mp hi).2))
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (perturbed_count hℓ hd hP hdℓ hf hs hy b)
    (by positivity : 0 ≤ 2*ℓ*(b:ℝ)⁻¹)).trans_eq (by field_simp; ring)

end PrimeReduction.Lattice
end
end

/- ## CellSpacing -/
section
/-
# Spacing of the lattice-cell phases

For cell start m, the progression step for mode j is j floor(X/m)/m.
Its replacement j X/m² is monotone and separated, and the rounding
error is within the permitted tolerance for the geometric average.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice

variable {X M m n c i j K ℓ : ℕ}

def cellStart (M ℓ c : ℕ) := M + c*ℓ

def cellAngle (X j m : ℕ) : ℝ := (j:ℝ) * (↑(X/m:ℕ):ℝ) / m

theorem cellStart_bounds (hc : c ∈ range (M/ℓ)) :
    M ≤ cellStart M ℓ c ∧ cellStart M ℓ c + ℓ ≤ 2*M := by
  have hl : c+1 ≤ M/ℓ := mem_range.mp hc
  have ht := (Nat.mul_le_mul_right ℓ hl).trans (Nat.div_mul_le_self M ℓ)
  rw [Nat.add_mul, Nat.one_mul] at ht
  unfold cellStart
  omega

end PrimeReduction.Lattice
end
end

/- ## BlockAlgebra -/
section
/-
# Dimensionless parameters for the finite block costs

Use q = H/X, J = H²/X, a = M q and b = H/M, so a b = J.
The scale d absorbs logarithms and R bounds the cell length in units
of a. All estimates in this file are finite inequalities.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice

structure CellScale (X H M A B ℓ K : ℕ) (q J a b d R L : ℝ) : Prop where
  x : 1 ≤ (X:ℝ)
  y : 1 ≤ (H:ℝ)
  m : 1 ≤ (M:ℝ)
  dm : d^2 ≤ (M:ℝ)
  qpos : 0 < q
  qx : q*X = H
  Jy : J = H*q
  am : a = M*q
  bm : b*M = H
  Jab : J = a*b
  dlarge : 1 ≤ d
  Rlarge : 1 ≤ R
  alarge : d^2 ≤ a
  blarge : d^2 ≤ b
  small : q*J*R^2*d^6 ≤ 1
  log : logScale X ≤ d
  Aup : (A:ℝ) ≤ 8*a
  Bup : (B:ℝ) ≤ 8*b
  ℓup : (ℓ:ℝ) ≤ a*R
  ℓlow : a*d^4 ≤ (ℓ:ℝ)
  Klow : a*d^4 ≤ (K:ℝ)
  Lip : 0 ≤ L
  Lupper : L ≤ 10^6*q

namespace CellScale

variable {X H M A B ℓ K : ℕ} {q J a b d R L : ℝ}
  (h : CellScale X H M A B ℓ K q J a b d R L)

include h

theorem xp : 0 < (X:ℝ) := zero_lt_one.trans_le h.x
theorem yp : 0 < (H:ℝ) := zero_lt_one.trans_le h.y
theorem mp : 0 < (M:ℝ) := zero_lt_one.trans_le h.m
theorem dp : 0 < d := zero_lt_one.trans_le h.dlarge
theorem Rp : 0 < R := zero_lt_one.trans_le h.Rlarge

theorem a1 : 1 ≤ a := (one_le_pow₀ h.dlarge).trans h.alarge
theorem b1 : 1 ≤ b := (one_le_pow₀ h.dlarge).trans h.blarge
theorem ap : 0 < a := zero_lt_one.trans_le h.a1
theorem bp : 0 < b := zero_lt_one.trans_le h.b1
theorem J1 : 1 ≤ J := by rw [h.Jab]; exact one_le_mul_of_one_le_of_one_le h.a1 h.b1
theorem Jp : 0 < J := zero_lt_one.trans_le h.J1

theorem aJ : a ≤ J := by rw [h.Jab]; exact le_mul_of_one_le_right h.ap.le h.b1
theorem bJ : b ≤ J := by rw [h.Jab]; exact le_mul_of_one_le_left h.bp.le h.a1

theorem power : q*J*R^2 ≤ 1/d^2 := by
  have hd := h.dp
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.dlarge (by norm_num : 2 ≤ 6))
    (mul_nonneg (mul_nonneg h.qpos.le h.Jp.le) (sq_nonneg R))).trans h.small

theorem density : q*J ≤ 1/d^2 :=
  (le_mul_of_one_le_right (mul_nonneg h.qpos.le h.Jp.le)
    (one_le_pow₀ h.Rlarge : 1 ≤ R^2)).trans h.power

theorem relative : q ≤ 1/d^2 :=
  (le_mul_of_one_le_right h.qpos.le h.J1).trans h.density

theorem radius : q*R ≤ 1/d^2 := by
  have hq := h.qpos
  have hJ := h.Jp
  have hR := h.Rp
  exact (mul_le_mul (le_mul_of_one_le_right hq.le h.J1)
    (le_self_pow₀ h.Rlarge (by norm_num : 2 ≠ 0)) hR.le (by positivity)).trans h.power

theorem height : 2*(H:ℝ)+1 ≤ 3*H := by linarith only [h.y]
theorem A1 : (A:ℝ)+1 ≤ 9*a := by linarith only [h.Aup,h.a1]
theorem B1 : (B:ℝ)+1 ≤ 9*b := by linarith only [h.Bup,h.b1]

theorem area : (A:ℝ)*B ≤ 64*J := by
  have := h.ap
  exact (mul_le_mul h.Aup h.Bup (by positivity) (by positivity)).trans_eq (by rw [h.Jab]; ring)

theorem var : variation 192 L ≤ 10^14*q := by
  unfold variation
  linarith only [h.Lupper,h.qpos]

theorem var0 : 0 ≤ variation 192 L := by
  have := h.Lip
  unfold variation
  positivity

theorem ax : a*X/(M:ℝ)^2 = b := by
  have ht := h.mp
  rw [h.am, mul_assoc, h.qx, ← h.bm]
  field_simp

theorem ay : a ≤ J/d^2 := by
  have hd := h.dp
  rw [le_div_iff₀ (by positivity), h.Jab]
  exact mul_le_mul_of_nonneg_left h.blarge h.ap.le

theorem by_le : b ≤ J/d^2 := by
  have hd := h.dp
  rw [le_div_iff₀ (by positivity), h.Jab, mul_comm]
  exact mul_le_mul_of_nonneg_right h.alarge h.bp.le

theorem Jratio : J ≤ H*(1/d^2) := by
  rw [h.Jy]
  exact mul_le_mul_of_nonneg_left h.relative h.yp.le

theorem Jlength : J*R ≤ H*(1/d^2) := by
  rw [h.Jy, mul_assoc]
  exact mul_le_mul_of_nonneg_left h.radius h.yp.le

theorem shift_cost : shiftError M A B 192 ≤ 10^40*(H*J/d) := by
  have ha := h.ap
  have hb := h.bp
  have hd := h.dp
  have hJ := h.Jp
  have hAB : (A:ℝ)+B+2 ≤ 9*a+9*b := by linarith only [h.A1,h.B1]
  have hJ2 : J^2 ≤ (H:ℝ)*J/d^2 := by
    rw [sq, mul_comm (H:ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_one_div] using h.Jratio) hJ.le
  unfold shiftError
  calc
    _ ≤ 9*b * 192^4 * (M*(9*a+9*b) + 4*(8*a)^2*(8*b)) := by
      have := h.Aup
      have := h.Bup
      have := h.B1
      gcongr
    _ = 9 * 192^4 * (9*H*a + 9*H*b + 2048*J^2) := by
      rw [← h.bm, h.Jab]
      ring
    _ ≤ 9 * 192^4 * (9*H*(J/d^2) + 9*H*(J/d^2) + 2048*(H*J/d^2)) := by
      have := h.ay
      have := h.by_le
      gcongr
    _ = (9 * 192^4 * (9+9+2048)) * ((H:ℝ)*J/d^2) := by ring
    _ ≤ _ := by
      have he : d ≤ d^2 := le_self_pow₀ h.dlarge (by norm_num)
      gcongr
      norm_num

theorem slab_cost : slabLoss X H M A B 192 L ≤ 10^40*(H*J/d) := by
  have ha := h.ap
  have hb := h.bp
  have hd := h.dp
  have hJ := h.Jp
  have hq := h.qpos
  have hx := h.xp
  have hm := h.mp
  have hV := h.var0
  have hd' := h.dlarge
  have hlog := logScale_pos X
  have hu : (A:ℝ)*X/(M:ℝ)^2+B ≤ 16*b := by
    have ht := h.Aup
    apply le_trans (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ht (Nat.cast_nonneg _)) (sq_nonneg _)) h.Bup)
    rw [mul_assoc, mul_div_assoc, h.ax]
    exact le_of_eq (by ring)
  have hw : 6 * variation 192 L * (A*(X:ℝ)/(M:ℝ)^2+B) + 192^4/M ≤
      (96*10^14 + 192^4) * (1/d^2) := by
    have hq' : q*b ≤ 1/d^2 := (mul_le_mul_of_nonneg_left h.bJ hq.le).trans h.density
    calc
      _ ≤ 6 * (10^14*q) * (16*b) + 192^4/d^2 := by
        have := h.var
        have := h.dm
        gcongr
      _ = 96*10^14*(q*b) + 192^4*(1/d^2) := by ring
      _ ≤ _ := by rw [add_mul]; gcongr
  have he : b*((M:ℝ)^2/X) = a := by
    rw [sq, ← mul_div_assoc, ← mul_assoc, h.bm, ← h.qx, h.am]
    field_simp
  unfold slabLoss
  calc
    _ ≤ 64*J * (3*H*((96*10^14 + 192^4) * (1/d^2))) +
        8*b*(3*H)*192^4*(2*(M:ℝ)^2/X)*d := by
      have := h.area
      have := h.Bup
      have := h.height
      have := h.log
      gcongr
    _ = (64*3*(96*10^14 + 192^4)) * (H*J/d^2) + (48*192^4) * H * a * d := by
      nth_rw 1 [← he]
      ring
    _ ≤ (64*3*(96*10^14 + 192^4)) * (H*J/d) + (48*192^4) * H * (J/d^2) * d := by
      have := h.ay
      have := le_self_pow₀ h.dlarge (by norm_num : 2 ≠ 0)
      gcongr
    _ = (64*3*(96*10^14 + 192^4) + 48*192^4) * (H*J/d) := by field_simp
    _ ≤ _ := by gcongr; norm_num

theorem drift_max : drift X M A B ℓ ≤ 171*J*R^2 := by
  have ha := h.ap
  have hb := h.bp
  have hr := h.Rp
  have h₁ : (ℓ:ℝ)+A ≤ 9*a*R := by
    linarith only [h.ℓup,h.Aup,le_mul_of_one_le_right ha.le h.Rlarge]
  have h₂ : 2+(B:ℝ)+(ℓ:ℝ)*X/(M:ℝ)^2+B ≤ 19*b*R := by
    have ht : (ℓ:ℝ)*X/(M:ℝ)^2 ≤ b*R := by
      have := h.ℓup
      calc
        _ ≤ a*R*X/(M:ℝ)^2 := by gcongr
        _ = _ := by rw [← h.ax]; ring
    linarith only [h.b1, h.Bup, ht, le_mul_of_one_le_right hb.le h.Rlarge]
  unfold drift
  rw [mul_comm (B:ℝ), ← mul_add]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by rw [h.Jab]; ring)

theorem var_drift : variation 192 L * drift X M A B ℓ ≤ 171*10^14*(1/d^2) := by
  have hq := h.qpos
  have hD : 0 ≤ drift X M A B ℓ := by unfold drift; positivity
  have hJ := h.Jp
  have hr := h.Rp
  apply (mul_le_mul h.var h.drift_max hD (by positivity)).trans
  rw [show 10^14*q*(171*J*R^2) = 171*10^14*(q*J*R^2) by ring]
  exact mul_le_mul_of_nonneg_left h.power (by positivity)

private lemma partial_cost :
    ℓ * (((B:ℝ)+1)*192^4 + (2*(H:ℝ)+1)*192^4/M) ≤
      12*192^4 * (H/d^2) := by
  have ha := h.ap
  have hb := h.bp
  have hr := h.Rp
  have hm := h.mp
  calc
    _ ≤ a*R * (9*b*192^4 + 3*H*192^4/M) := by
      have := h.ℓup
      have := h.B1
      have := h.height
      gcongr
    _ = 12*192^4 * (J*R) := by rw [← h.bm, h.Jab]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [mul_one_div] using h.Jlength) (by positivity)

private lemma moving_cost :
    M * (2*((B:ℝ)+1)*variation 192 L*drift X M A B ℓ +
      (2*(H:ℝ)+1)*(variation 192 L*drift X M A B ℓ/M + 192^4*ℓ/(M:ℝ)^2)) ≤
      (21*171*10^14 + 3*192^4) * (H/d^2) := by
  have hb := h.bp
  have hd := h.dp
  have hm := h.mp
  have hv := h.var0
  have hD : 0 ≤ drift X M A B ℓ := by unfold drift; positivity
  have he : (ℓ:ℝ)/M ≤ 1/d^2 := by
    apply le_trans _ h.radius
    rw [div_le_iff₀ hm]
    exact h.ℓup.trans_eq (by rw [h.am]; ring)
  let v := variation 192 L * drift X M A B ℓ
  have hv' : 0 ≤ v := mul_nonneg hv hD
  have hw : v ≤ 171*10^14*(1/d^2) := h.var_drift
  calc
    _ = 2*((B:ℝ)+1)*M*v + (2*(H:ℝ)+1)*(v + 192^4*((ℓ:ℝ)/M)) := by
      unfold v
      field_simp
    _ ≤ 2*(9*b)*M*(171*10^14*(1/d^2)) +
        3*H*(171*10^14*(1/d^2) + 192^4*(1/d^2)) := by
      have := h.height
      have := h.B1
      gcongr
    _ = _ := by rw [← h.bm]; ring

private lemma band_cost :
    M * (4*(M:ℝ)*((B:ℝ)+1)*variation 192 L * logScale X *
      ((1:ℝ)/K + 10000*logScale X/ℓ)) ≤ 36*10^14*10001*(H/d^2) := by
  have ha := h.ap
  have hb := h.bp
  have hd := h.dp
  have hm := h.mp
  have hq := h.qpos
  have hv := h.var0
  have hlog := logScale_pos X
  have hu : (1:ℝ)/K + 10000*logScale X/ℓ ≤ 10001/(a*d^3) := by
    calc
      _ ≤ 1/(a*d^4) + 10000*d/(a*d^4) := by
        have := h.Klow
        have := h.ℓlow
        have := h.log
        gcongr
      _ ≤ _ := by field_simp; linarith only [h.dlarge]
  calc
    _ ≤ M * (4*(M:ℝ)*(9*b)*(10^14*q)*d*(10001/(a*d^3))) := by
      have := h.B1
      have := h.var
      have := h.log
      gcongr
    _ = _ := by rw [h.am, ← h.bm]; field_simp; norm_num

theorem cell_cost : cellLoss X H M A B ℓ K 192 L ≤ 10^40*(H*J/d) := by
  have hd := h.dp
  have hJ := h.Jp
  have hv := h.var0
  have hlog := logScale_pos X
  have hD : 0 ≤ drift X M A B ℓ := by unfold drift; positivity
  unfold cellLoss
  apply (mul_le_mul h.area
    (add_le_add (add_le_add h.partial_cost h.moving_cost) h.band_cost)
    (by positivity) (by positivity)).trans
  calc
    _ = 64 * (12*192^4 + (21*171*10^14 + 3*192^4) + 36*10^14*10001) * (H*J/d^2) := by ring
    _ ≤ _ := by
      have := le_self_pow₀ h.dlarge (by norm_num : 2 ≠ 0)
      gcongr
      norm_num

end CellScale
end PrimeReduction.Lattice
end
end

/- ## GridAlgebra -/
section
/-
# Row truncation and finite hyperbola costs

The retained rows begin at H/d. A common set of frequency cutoffs
works across all dyadic blocks.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

def bandParams (W d J : ℝ) : Parameters where
  T := d^2
  Ω := d^2
  freq := J*d
  chirpFreq := J*W^2000
  denom := ⌊W^201⌋₊
  num := ⌊W^401⌋₊
  offset := ⌊W^602⌋₊

def wideRows (N H : ℕ) [NeZero N] (d : ℝ) :=
  (gridRows N H).filter fun u => (H:ℝ)/d ≤ u.val

variable {N : ℕ} [NeZero N] {X H M A B ℓ K : ℕ} {q J a b d R L W : ℝ}

theorem wideRows_sub : wideRows N H d ⊆ gridRows N H := filter_subset _ _

theorem wideRows_card : ((wideRows N H d).card:ℝ) ≤ 2*(H:ℝ) := by
  have h : (wideRows N H d).card ≤ (Icc 1 (2*H)).card := by
    apply card_le_card_of_injOn ZMod.val _ (ZMod.val_injective N).injOn
    exact fun _ hu => mem_Icc.mpr (mem_gridRows.mp (wideRows_sub hu))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact_mod_cast h

namespace CellScale

variable (h : CellScale X H M A B ℓ K q J a b d R L)
include h

end CellScale
end PrimeReduction.Lattice
end
end

/- ## BlockCutoffs -/
section
/-
# Verifying the Fourier cutoffs and the cell widths

With d = W^100, the normalized frequency and phase bounds are J d
and J W^2000. The remaining estimates account for all integer parts.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

structure CutScale (X H M A B ℓ K : ℕ) (q J a b d R L W : ℝ) : Prop
    extends CellScale X H M A B ℓ K q J a b d R L where
  Wlarge : 10^6 ≤ W
  de : d = W^100
  alow : W^1000 ≤ a
  blow : W^1000 ≤ b
  Aeq : A = ⌊8*a⌋₊
  Beq : B = ⌊8*b⌋₊
  Kup : (K:ℝ) ≤ a*d^5
  sep : 2*H ≤ X
  short : M ≤ H

namespace CutScale

variable {N : ℕ} [NeZero N] {X H M A B ℓ K : ℕ} {q J a b d R L W : ℝ}
  (h : CutScale X H M A B ℓ K q J a b d R L W)

include h

theorem W1 : 1 ≤ W := by linarith only [h.Wlarge]
theorem Wp : 0 < W := zero_lt_one.trans_le h.W1
theorem dW : W ≤ d := h.de ▸ le_self_pow₀ h.W1 (by norm_num)
theorem d2 : 2 ≤ d := by linarith only [h.Wlarge,h.dW]

theorem Aside : a ≤ (A:ℝ) := by
  rw [h.Aeq]
  linarith only [Nat.lt_floor_add_one (8*a), h.a1]

theorem Bside : b ≤ (B:ℝ) := by
  rw [h.Beq]
  linarith only [Nat.lt_floor_add_one (8*b), h.b1]

theorem area_low : J ≤ (A:ℝ)*B := by
  rw [h.Jab]
  exact mul_le_mul h.Aside h.Bside h.bp.le (Nat.cast_nonneg _)

theorem rad : Cyclic.radius A B (d^2) ≤ 24*d^6/J := by
  unfold Cyclic.radius
  rw [← pow_mul, show 2*3=6 by norm_num]
  exact div_le_div_of_nonneg_left (by positivity) h.Jp h.area_low

theorem rad_le : Cyclic.radius A B (d^2) ≤ 24 := by
  apply h.rad.trans
  rw [div_le_iff₀ h.Jp, h.de, ← pow_mul]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h.W1 (by norm_num : 100*6 ≤ 1000)).trans
    (h.alow.trans h.aJ)) (by norm_num)

private lemma cutA : 2*d^2 ≤ A := by
  have hw := h.Wp
  apply le_trans _ (h.alow.trans h.Aside)
  rw [h.de, ← pow_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ W by linarith only [h.Wlarge])
    (by positivity : 0 ≤ W^(100*2))).trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h.W1 (by norm_num))

private lemma cutB : 12*(d^2)^3 ≤ B := by
  have hw := h.Wp
  apply le_trans _ (h.blow.trans h.Bside)
  rw [h.de, ← pow_mul, ← pow_mul]
  exact (mul_le_mul_of_nonneg_right (show 12 ≤ W by linarith only [h.Wlarge])
    (by positivity : 0 ≤ W^(100*2*3))).trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h.W1 (by norm_num))

private lemma cutDenom : 2*d^2 ≤ (⌊W^201⌋₊:ℝ) := by
  have he : W^201 = d^2 * W := by rw [h.de, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 2) h.dlarge
  nlinarith only [Nat.lt_floor_add_one (W^201), he, hd,
    mul_le_mul_of_nonneg_left h.Wlarge (sq_nonneg d)]

private lemma cutNum : 2*d^2*d^2 + Cyclic.radius A B (d^2) ≤ (⌊W^401⌋₊:ℝ) := by
  have he : W^401 = d^4 * W := by rw [h.de, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 4) h.dlarge
  linarith only [Nat.lt_floor_add_one (W^401), he, hd, h.rad_le,
    mul_le_mul_of_nonneg_left h.Wlarge (by positivity : 0 ≤ d^4)]

private lemma cutOffset {u : ZMod N} (hhi : (N:ℝ) ≤ 65*H) (hu : u ∈ wideRows N H d) :
    Cyclic.radius A B (d^2) * (N*(u.val:ℝ)/X) + 1/2 ≤ (⌊W^602⌋₊:ℝ) := by
  have hJ := h.Jp
  have hx := h.xp
  have hn : N*(u.val:ℝ)/X ≤ 130*J := by
    have hu' : (u.val:ℝ) ≤ 2*H := by exact_mod_cast (mem_gridRows.mp (wideRows_sub hu)).2
    calc
      _ ≤ 65*H*(2*H)/(X:ℝ) := by gcongr
      _ = _ := by rw [h.Jy, ← h.qx]; field_simp; ring
  apply le_trans (add_le_add (mul_le_mul h.rad hn (by positivity) (by positivity)) (le_refl _))
  rw [show 24*d^6/J*(130*J) = 3120*d^6 by field_simp; ring]
  have he : W^601 = d^6 * W := by rw [h.de, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 6) h.dlarge
  linarith only [Nat.lt_floor_add_one (W^602), he, hd,
    pow_le_pow_right₀ h.W1 (by norm_num : 601 ≤ 602),
    mul_le_mul_of_nonneg_left h.Wlarge (by positivity : 0 ≤ d^6)]

private lemma cutAngle {u : ZMod N} (hlo : (H:ℝ) ≤ N) (hu : u ∈ wideRows N H d) :
    J*d * X ≤ d^2 * (N*(u.val:ℝ)) := by
  have hd := h.dp
  have hu' := (mem_filter.mp hu).2
  calc
    _ = d^2 * (H*(H/d)) := by rw [h.Jy, ← h.qx]; field_simp
    _ ≤ _ := by gcongr

omit [NeZero N] in
private lemma cutVariation (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    L + 192 * (2*Real.pi * (((⌊W^401⌋₊:ℝ)/X)*N)) ≤
      (4*(J*W^2000)/N)*(1/W^1000) := by
  have hw := h.Wp
  have hx := h.xp
  have hy := h.yp
  have hn := hy.trans_le hlo
  have hq := h.qpos
  have hJ := h.Jp
  have hp := Real.pi_pos
  have hu : 65*(10^6 + 192*2*4*65*W^401) ≤ 4*W^1000 := by
    have he : W^403 = W^401 * W^2 := by rw [← pow_add]
    have hm : ((10:ℝ)^6)^2 ≤ W^2 := pow_le_pow_left₀ (by positivity) h.Wlarge _
    linarith only [one_le_pow₀ (n := 401) h.W1, he,
      mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ W^401),
      pow_le_pow_right₀ h.W1 (by norm_num : 403 ≤ 1000)]
  calc
    _ ≤ 10^6*q + 192*(2*4*(W^401/X*(65*H))) := by
      have := Nat.floor_le (by positivity : 0 ≤ W^401)
      have := h.Lupper
      have := Real.pi_lt_four.le
      gcongr
    _ = (65*(10^6 + 192*2*4*65*W^401))*(q/65) := by rw [← h.qx]; field_simp
    _ ≤ 4*W^1000*(q/65) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (4*(J*W^2000)/(65*H))*(1/W^1000) := by rw [h.Jy]; field_simp
    _ ≤ _ := by gcongr

theorem admissible (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    Admissible (bandParams W d J) X A B (wideRows N H d) 192 L (1/W^1000) := by
  have hw := h.Wp
  have hJ := h.Jp
  have hd := h.dp
  exact ⟨one_le_pow₀ h.dlarge,h.cutA,h.cutB,h.cutDenom,h.cutNum,
    mul_pos hJ hd,fun _ hu => h.cutAngle hlo hu,fun _ hu => h.cutOffset hhi hu,
    mul_pos hJ (pow_pos hw _),h.cutVariation hlo hhi⟩

private lemma shiftA : 4*M*H/(X-H) ≤ A := by
  have hx := h.xp
  have hy := h.yp
  have hs : 2*(H:ℝ) ≤ X := by exact_mod_cast h.sep
  have hgap : (0:ℝ) < X-(H:ℝ) := by linarith
  have hX : H ≤ X := by have := h.sep; omega
  rw [h.Aeq]
  apply Nat.le_floor
  apply (Nat.cast_div_le (m := 4*M*H) (n := X-H)).trans
  rw [Nat.cast_sub hX, div_le_iff₀ hgap, h.am]
  push_cast
  have he : (H:ℝ) ≤ 2*q*(X-(H:ℝ)) := by
    linarith only [h.qx, mul_le_mul_of_nonneg_left hs h.qpos.le]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) M)]

private lemma shiftB : 2*H/M ≤ B := by
  have hm := h.mp
  have hb := h.bp
  rw [h.Beq]
  apply Nat.le_floor
  apply (Nat.cast_div_le (m := 2*H) (n := M)).trans
  rw [div_le_iff₀ hm, Nat.cast_mul, Nat.cast_ofNat, ← h.bm]
  nlinarith [mul_pos hm hb]

private lemma shortA : A ≤ X := by
  have hd := h.dp
  have hd' : 8 ≤ d^2 := by
    have ht : 8 ≤ d := by linarith only [h.Wlarge,h.dW]
    exact ht.trans (le_self_pow₀ h.dlarge (by norm_num))
  have hq : 8*q ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left h.relative (by norm_num : (0:ℝ) ≤ 8)).trans
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact hd'
  have hm : M ≤ X := by have := h.short; have := h.sep; omega
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans h.Aup
  rw [h.am, mul_left_comm]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hq).trans (Nat.cast_le.mpr hm)

private lemma pad {N : ℕ} (hN : N = 64*H+1) : 4*H + 2*M*B + 1 < N := by
  have he : (M:ℝ)*B ≤ 8*H := by
    apply (mul_le_mul_of_nonneg_left h.Bup (Nat.cast_nonneg _)).trans_eq
    rw [← h.bm]
    ring
  have he' : M*B ≤ 8*H := by exact_mod_cast he
  have hp : 1 ≤ H := by exact_mod_cast h.y
  rw [Nat.mul_assoc]
  omega

private lemma widths : 2 ≤ ℓ ∧ 2 ≤ K := by
  have he : 2 ≤ a*d^4 := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ d^4) h.a1)
    exact h.d2.trans (le_self_pow₀ h.dlarge (by norm_num))
  exact ⟨by exact_mod_cast he.trans h.ℓlow, by exact_mod_cast he.trans h.Klow⟩

private lemma small_five : q*J*R^2*d^5 ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.dlarge (by norm_num : 5 ≤ 6))
    (mul_nonneg (mul_nonneg h.qpos.le h.Jp.le) (sq_nonneg R))).trans h.small

private lemma slopeRound : K*ℓ ≤ M := by
  have hd := h.dp
  have ha := h.ap
  have hq := h.qpos
  have hJ := h.Jp
  have hr := h.Rp
  have he : q*a*R*d^5 ≤ 1 := by
    apply le_trans _ h.small_five
    have := h.aJ
    have := le_self_pow₀ h.Rlarge (by norm_num : 2 ≠ 0)
    gcongr
  suffices (K:ℝ)*ℓ ≤ M by exact_mod_cast this
  calc
    _ ≤ a*d^5*(a*R) := by
      have := h.Kup
      have := h.ℓup
      gcongr
    _ = M*(q*a*R*d^5) := by rw [h.am]; ring
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) he

private lemma slopeStep : K*X*ℓ^2 ≤ M^3 := by
  have hd := h.dp
  have ha := h.ap
  have hr := h.Rp
  suffices (K:ℝ)*X*(ℓ:ℝ)^2 ≤ (M:ℝ)^3 by exact_mod_cast this
  calc
    _ ≤ a*d^5*X*(a*R)^2 := by
      have := h.Kup
      have := h.ℓup
      gcongr
    _ = (M:ℝ)^3 * (q*J*R^2*d^5) := by rw [h.am, h.Jy, ← h.qx]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h.small_five

omit [NeZero N] in
theorem group_size (hN : N = 64*H+1) : (H:ℝ) ≤ N ∧ (N:ℝ) ≤ 65*H := by
  have hp : 1 ≤ H := by exact_mod_cast h.y
  exact ⟨by exact_mod_cast (by omega : H ≤ N), by exact_mod_cast (by omega : N ≤ 65*H)⟩

theorem ready (hN : N = 64*H+1) :
    BlockReady (bandParams W d J) (wideRows N H d) X H M A B ℓ K 192 L (1/W^1000) := by
  obtain ⟨hlo,hhi⟩ := h.group_size hN
  obtain ⟨hℓ,hK⟩ := h.widths
  refine ⟨h.pad hN,wideRows_sub,h.admissible hlo hhi,h.shiftA,h.shiftB,h.shortA,
    by omega,by omega,?_,?_,h.slopeRound,h.slopeStep⟩
  · exact (Nat.mul_le_mul_right ℓ hK).trans h.slopeRound
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left K hℓ).trans h.slopeRound

end CutScale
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

def WeightedBilinear (X H U : ℕ) (g w : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, (∀ m, |a m| ≤ w m) → (∀ n, |b n| ≤ w n) →
    |∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H) with
       m*n ∈ Icc (X-H) (X+H), a m * b n * g (m*n)| ≤ E

def RationalWaves (X H T : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ T → ∀ p : ℤ, p.natAbs ≤ T →
    ∀ β : ℝ, |β| ≤ T*(H:ℝ)/X →
      ‖quadWave X H g ((p:ℝ)/(2*q*X)) β‖ ≤ (H:ℝ)/T

structure BilinearRange (X H U R T : ℕ) : Prop where
  x : 3 ≤ X
  sep : 2*H ≤ X
  level : T ≤ R
  log : logScale X ≤ R
  lower : R^500 * X ≤ U * H
  upper : R^500 * H^3 ≤ X^2

def WeightedEstimate (C ε : ℝ) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ ∀ {X H U R : ℕ} {c g : ℕ → ℝ} {L : ℝ},
    BilinearRange X H U R T → Majorant R c C →
    Window X H g C L → L ≤ C*H/X → RationalWaves X H T g →
    WeightedBilinear X H U g (divisorSum R c) (ε*H*Real.log X)

def RoughEstimate (C ε : ℝ) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ ∀ {X H U R z : ℕ} {c g : ℕ → ℝ} {L : ℝ},
    BilinearRange X H U R T → Majorant R c C →
    (∀ n, Real.log X * rho z n ≤ divisorSum R c n) →
    Window X H g C L → L ≤ C*H/X → RationalWaves X H T g →
    WeightedBilinear X H U g (rho z) (ε*H/Real.log X)

theorem WeightedBilinear.mono {X H U : ℕ} {g w : ℕ → ℝ} {E E' : ℝ}
    (h : WeightedBilinear X H U g w E) (he : E ≤ E') :
    WeightedBilinear X H U g w E' :=
  fun a b ha hb => (h a b ha hb).trans he

theorem WeightedEstimate.rough {C ε : ℝ} (h : WeightedEstimate C ε) : RoughEstimate C ε := by
  obtain ⟨T,hT,h⟩ := h
  refine ⟨T,hT,?_⟩
  intro X H U R z c g L hR hc hmajor hg hL hw a b ha hb
  have hx : 1 < (X:ℝ) := by exact_mod_cast (by have := hR.x; omega : 1 < X)
  have hp := Real.log_pos hx
  have hb' (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ rho z n) (n : ℕ) :
      |Real.log X * f n| ≤ divisorSum R c n := by
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (hf n) hp.le).trans (hmajor n)
  have he := h hR hc hg hL hw (fun m => Real.log X * a m) (fun n => Real.log X * b n)
    (hb' a ha) (hb' b hb)
  apply le_of_mul_le_mul_left _ (show 0 < Real.log X ^ 2 by positivity)
  rw [← abs_of_nonneg (sq_nonneg (Real.log X)), ← abs_mul]
  simp only [mul_sum]
  simp only [show ∀ m n : ℕ, Real.log X * a m * (Real.log X * b n) * g (m*n) =
    Real.log X ^ 2 * (a m * b n * g (m*n)) by intros; ring] at he
  exact he.trans_eq (by rw [abs_of_nonneg (sq_nonneg _)]; field_simp)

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

/- ## SmallSplit -/
section
/-
# First crossings in an ordered factorization

First separate the first coordinate larger than U. On the remaining
tapes mark the first prefix whose product exceeds U. The marking
condition depends only on that prefix, so a large complementary product
gives a Cartesian product of two sets of tapes. If the complementary
product is small, the last coordinate of the prefix lies in a narrow band.
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}

lemma split_large_real (h : U ≤ N) (z k : ℕ) (g : ℕ → ℝ) :
    (∑ v ∈ tapes z N (Fin (k+1)), g (∏ j, v j)) =
      (∑ v ∈ tapes z U (Fin (k+1)), g (∏ j, v j)) +
      ∑ i : Fin (k+1), ∑ u ∈ before z N U i,
        ∑ r ∈ choices z N with U < r, g ((∏ j, u j)*r) := by
  apply Complex.ofReal_inj.mp
  simpa only [multilinear,Complex.ofReal_sum,Complex.ofReal_add,
    mark_reindex z U N (F:=fun n => (g n:ℂ))] using
    split_large h z k (fun n => (g n:ℂ))

def lead (v : Fin (k+1) → ℕ) (i : Fin (k+1)) := ∏ j ∈ Iic i, v j
def trail (v : Fin (k+1) → ℕ) (i : Fin (k+1)) :=
  ∏ j : {j // ¬ j ≤ i}, v j

lemma lead_eq (v : Fin (k+1) → ℕ) (i : Fin (k+1)) :
    lead v i = ∏ j : {j // j ≤ i}, v j :=
  prod_subtype _ (fun _ => mem_Iic) v

lemma lead_mul_trail (v : Fin (k+1) → ℕ) (i : Fin (k+1)) :
    lead v i * trail v i = ∏ j, v j := by
  rw [lead_eq]
  exact Fintype.prod_subtype_mul_prod_subtype (· ≤ i) v

lemma split_cross (z k : ℕ) (h : ∀ n ≤ U, g n = 0) :
    (∑ v ∈ tapes z U (Fin (k+1)), g (∏ j, v j)) =
      ∑ i : Fin (k+1),
        ((∑ v ∈ tapes z U (Fin (k+1)) with firstLarge U (lead v) i ∧ U < trail v i,
            g (∏ j, v j)) +
         (∑ v ∈ tapes z U (Fin (k+1)) with firstLarge U (lead v) i ∧ trail v i ≤ U,
            g (∏ j, v j))) := by
  simp only [sum_filter, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v _
  let c := g (∏ j, v j)
  have hz : (if ∀ i, lead v i ≤ U then (c:ℂ) else 0) = 0 := by
    split
    · rename_i he
      have hu := he (Fin.last k)
      have ht : Iic (Fin.last k) = univ := by ext; simp [Fin.le_last]
      rw [lead,ht] at hu
      simp [c,h _ hu]
    · rfl
  have he := mark_one U (lead v) (c:ℂ)
  rw [hz,zero_add] at he
  apply Complex.ofReal_inj.mp
  rw [← show (∑ i, if firstLarge U (lead v) i then (c:ℂ) else 0) =
      (g (∏ j, v j):ℂ) from he,Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro i _
  change _ = (((if _ then c else 0) + (if _ then c else 0) : ℝ):ℂ)
  by_cases hm : firstLarge U (lead v) i
  · rcases lt_or_ge U (trail v i) with ht|ht
    · simp [hm,ht,ht.not_ge]
    · simp [hm,ht,ht.not_gt]
  · simp [hm]

def front (i : Fin (k+1)) (x : {j // j ≤ i} → ℕ) (j : Fin (k+1)) :=
  if h : j ≤ i then x ⟨j,h⟩ else 1

def leftTapes (z U : ℕ) (i : Fin (k+1)) :=
  (tapes z U {j // j ≤ i}).filter fun x => firstLarge U (lead (front i x)) i

def rightTapes (z U : ℕ) (i : Fin (k+1)) :=
  (tapes z U {j // ¬ j ≤ i}).filter fun x => U < ∏ j, x j

lemma front_lead (i : Fin (k+1)) (x : {j // j ≤ i} → ℕ) :
    lead (front i x) i = ∏ j, x j := by
  rw [lead_eq]
  exact prod_congr rfl (fun j _ => dif_pos j.property)

lemma front_mark (v : Fin (k+1) → ℕ) (i : Fin (k+1)) :
    firstLarge U (lead (front i (fun j => v j))) i ↔ firstLarge U (lead v) i := by
  have h (j) (hj : j ≤ i) : lead (front i (fun j => v j)) j = lead v j := by
    exact prod_congr rfl (fun l hl => dif_pos ((mem_Iic.mp hl).trans hj))
  unfold firstLarge
  rw [h _ le_rfl]
  exact and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun hj => by rw [h j hj.le]

lemma cross_reindex (z U : ℕ) (i : Fin (k+1)) (g : ℕ → ℝ) :
    (∑ v ∈ tapes z U (Fin (k+1)) with firstLarge U (lead v) i ∧ U < trail v i,
        g (∏ j, v j)) =
      ∑ x ∈ leftTapes z U i, ∑ y ∈ rightTapes z U i, g ((∏ j, x j)*(∏ j, y j)) := by
  rw [← sum_product']
  refine sum_equiv (Equiv.piEquivPiSubtypeProd (· ≤ i) (fun _ => ℕ)) ?_ ?_
  · intro v
    change _ ↔ ((fun j : {j // j ≤ i} => v j),(fun j : {j // ¬ j ≤ i} => v j)) ∈ _
    simp only [mem_filter,mem_product,leftTapes,rightTapes,front_mark,mem_tapes]
    constructor
    · rintro ⟨ht,hf,hh⟩
      exact ⟨⟨fun j => ht j,hf⟩,fun j => ht j,hh⟩
    · rintro ⟨⟨ht,hf⟩,ht',hh⟩
      refine ⟨?_,hf,hh⟩
      intro j
      exact if hj : j ≤ i then ht ⟨j,hj⟩ else ht' ⟨j,hj⟩
  · intro v _
    exact congrArg g (Fintype.prod_subtype_mul_prod_subtype (· ≤ i) v).symm

lemma prev_small {v : Fin (k+1) → ℕ} {i : Fin (k+1)} (hu : 1 ≤ U)
    (hm : firstLarge U (lead v) i) : (∏ j ∈ Iio i, v j) ≤ U := by
  by_cases h : (Iio i).Nonempty
  · let l := (Iio i).max' h
    have hl : l < i := mem_Iio.mp (max'_mem _ _)
    have he : Iio i = Iic l := by
      ext j
      exact ⟨fun hj => mem_Iic.mpr (le_max' _ _ hj),
        fun hj => mem_Iio.mpr ((mem_Iic.mp hj).trans_lt hl)⟩
    rw [he]
    exact hm.2 _ hl
  · rwa [not_nonempty_iff_eq_empty.mp h,prod_empty]

lemma narrow_coordinate {v : Fin (k+1) → ℕ} {i : Fin (k+1)} (hu : 1 ≤ U)
    (hm : firstLarge U (lead v) i) (ht : trail v i ≤ U)
    (hp : A*U*U < ∏ j, v j) : A < v i := by
  by_contra! hc
  have he : Iic i = insert i (Iio i) := by
    ext j
    simp only [mem_Iic,mem_insert,mem_Iio]
    exact le_iff_eq_or_lt
  have hne : i ∉ Iio i := by simp
  rw [← lead_mul_trail v i,lead,he,prod_insert hne] at hp
  exact hp.not_ge (Nat.mul_le_mul (Nat.mul_le_mul hc (prev_small hu hm)) ht)

lemma narrow_reindex (z U A : ℕ) (i : Fin (k+1)) (g : ℕ → ℝ) :
    (∑ v ∈ tapes z U (Fin (k+1)) with A < v i, |g (∏ j, v j)|) =
      ∑ r ∈ choices z U with A < r, ∑ u ∈ tapes z U (Fin k), |g (r*(∏ j, u j))| := by
  rw [← sum_product']
  refine sum_bij' (fun v _ => (v i,fun j => v (i.succAbove j)))
    (fun p _ => i.insertNth (α:=fun _ => ℕ) p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨ht,hf⟩ := mem_filter.mp hv
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_tapes.mp ht i,hf⟩,
      mem_tapes.mpr (fun j => mem_tapes.mp ht (i.succAbove j))⟩
  · rintro ⟨r,u⟩ hh
    obtain ⟨hr,hu⟩ := mem_product.mp hh
    obtain ⟨ht,hf⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_tapes.mpr ?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        simpa using ht
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
      simpa using mem_tapes.mp hu l
    · simpa using hf
  · exact fun v _ => i.insertNth_self_removeNth v
  · rintro ⟨r,u⟩ _
    simp
  · intro v _
    rw [Fin.prod_univ_succAbove v i]

theorem narrow_cross (z : ℕ) (i : Fin (k+1)) (hu : 1 ≤ U)
    (hp : ∀ n, g n ≠ 0 → A*U*U < n) :
    |∑ v ∈ tapes z U (Fin (k+1)) with firstLarge U (lead v) i ∧ trail v i ≤ U,
        g (∏ j, v j)| ≤
      ∑ r ∈ choices z U with A < r, ∑ u ∈ tapes z U (Fin k), |g (r*(∏ j, u j))| := by
  rw [← narrow_reindex z U A i g]
  apply (abs_sum_le_sum_abs _ _).trans
  let S := (tapes z U (Fin (k+1))).filter fun v =>
    firstLarge U (lead v) i ∧ trail v i ≤ U
  have hx : (S.filter fun v => A < v i) ⊆
      (tapes z U (Fin (k+1))).filter fun v => A < v i := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => abs_nonneg _))
  refine le_of_eq (sum_subset (filter_subset _ S) ?_).symm
  intro v hv hv'
  rw [abs_eq_zero]
  by_contra hg
  obtain ⟨hm,ht⟩ := (mem_filter.mp hv).2
  exact hv' (mem_filter.mpr ⟨hv,narrow_coordinate hu hm ht (hp _ hg)⟩)

end Small
end Erdos470.Elementary.Transfer
end
end

/- ## SmallGroup -/
section
/-
# Grouping and counting rough products

A product m appearing on the support has m < (z+1)^K. Each grouped
coefficient is therefore bounded by multiplicity K times the rough
indicator. This applies to either side independently.
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}

lemma mult_pos (K : ℕ) : 0 < (multiplicity K : ℝ) := by
  unfold multiplicity
  positivity

lemma mult_one (K : ℕ) : 1 ≤ (multiplicity K : ℝ) := by
  have hp : 0 < multiplicity K := by unfold multiplicity; positivity
  exact_mod_cast hp

section Group
variable {α β : Type} {S : Finset α} {T : Finset β}

def countAt {γ : Type} [DecidableEq γ] (S : Finset α) (f : α → γ) (n : γ) : ℝ :=
  ((S.filter (fun u => f u = n)).card : ℝ)

lemma countAt_nonneg {γ : Type} [DecidableEq γ] (S : Finset α) (f : α → γ) (n : γ) :
    0 ≤ countAt S f n := by unfold countAt; positivity

lemma group_one {γ : Type} [DecidableEq γ]
    (S : Finset α) (f : α → γ) (D : Finset γ) (w : γ → ℝ)
    (h : ∀ u ∈ S, w (f u) ≠ 0 → f u ∈ D) :
    (∑ u ∈ S, w (f u)) = ∑ n ∈ D, countAt S f n * w n := by
  rw [← sum_subset (filter_subset (fun u => f u ∈ D) S)
    (fun u hu hh => by_contra (fun hn => hh (mem_filter.mpr ⟨hu,h u hu hn⟩))),
    ← sum_fiberwise_eq_sum_filter S D f]
  refine sum_congr rfl ?_
  intro n _
  rw [countAt,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun u hu => congrArg w (mem_filter.mp hu).2

lemma count_product (S : Finset α) (T : Finset β) (f : α → ℕ) (k : β → ℕ) (m n : ℕ) :
    countAt (S ×ˢ T) (fun p => (f p.1,k p.2)) (m,n) =
      countAt S f m * countAt T k n := by
  simp only [countAt,Prod.mk.injEq]
  rw [filter_product (s:=S) (t:=T) (fun u => f u = m) (fun v => k v = n),card_product,
    Nat.cast_mul]

lemma group_pair (S : Finset α) (T : Finset β) (f : α → ℕ) (k : β → ℕ)
    (hwin : Window X H g 192 L)
    (h : ∀ u ∈ S, ∀ v ∈ T, g (f u*k v) ≠ 0 → U < f u ∧ U < k v) :
    (∑ u ∈ S, ∑ v ∈ T, g (f u*k v)) =
      ∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H) with m*n ∈ Icc (X-H) (X+H),
        countAt S f m * countAt T k n * g (m*n) := by
  let D := Icc (U+1) (X+H)
  let fk : α × β → ℕ × ℕ := fun p => (f p.1,k p.2)
  have hh : ∀ p ∈ S ×ˢ T, g (f p.1*k p.2) ≠ 0 → fk p ∈ D ×ˢ D := by
    rintro ⟨u,v⟩ hp hn
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨hm,hn'⟩ := h u hu v hv hn
    have ht := (mem_Icc.mp (hwin.support _ hn)).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_mul_of_pos_right _
      (by omega : 0 < k v)).trans ht⟩,mem_Icc.mpr ⟨hn',(Nat.le_mul_of_pos_left _
      (by omega : 0 < f u)).trans ht⟩⟩
  rw [← sum_product',group_one (S ×ˢ T) fk (D ×ˢ D) (fun p => g (p.1*p.2)) hh,sum_product]
  refine sum_congr rfl ?_
  intro m _
  simp only [fk,count_product]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro n hn hh'
  have he : g (m*n) = 0 :=
    by_contra fun hg => hh' (mem_filter.mpr ⟨hn,hwin.support _ hg⟩)
  rw [he,mul_zero]

lemma count_single {S : Finset ℕ} (hs : S ⊆ choices z N) (K n : ℕ) :
    countAt S id n ≤ (multiplicity K:ℝ)*rho z n := by
  by_cases hn : n ∈ S
  · have hr := (mem_choices.mp (hs hn)).2.2
    simpa [countAt,Finset.filter_eq',rho,hr,hn] using mult_one K
  · simpa [countAt,Finset.filter_eq',hn] using mul_nonneg (mult_pos K).le (rho_nonneg z n)

lemma count_tapes [Fintype α] [DecidableEq α] {A : Finset (α → ℕ)}
    (hs : A ⊆ tapes z N α) (hk : Fintype.card α ≤ K) {n : ℕ} (hn : n < (z+1)^K) :
    countAt A (fun v => ∏ j, v j) n ≤ (multiplicity K:ℝ)*rho z n := by
  by_cases hr : Rough z n
  · rw [rho,if_pos hr,mul_one]
    exact Nat.cast_le.mpr (tape_fiber_bound hs hk hn)
  · have he : fiber A n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨ht,he⟩ := mem_filter.mp hv
      exact hr (he ▸ tape_rough (hs ht))
    change ((fiber A n).card:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (mult_pos K).le (rho_nonneg z n)

def normalized (S : Finset α) (f : α → ℕ) (K D : ℕ) (n : ℕ) :=
  if n ≤ D then countAt S f n / multiplicity K else 0

lemma normalized_le {f : α → ℕ} {D : ℕ}
    (hs : ∀ n ≤ D, countAt S f n ≤ (multiplicity K:ℝ)*rho z n) (n : ℕ) :
    |normalized S f K D n| ≤ rho z n := by
  unfold normalized
  split
  · rename_i hn
    rw [abs_of_nonneg (div_nonneg (countAt_nonneg _ _ _) (mult_pos K).le),
      div_le_iff₀ (mult_pos K),mul_comm]
    exact hs n hn
  · rw [abs_zero]
    exact rho_nonneg _ _

lemma paired_le {f : α → ℕ} {k : β → ℕ} (hwin : Window X H g 192 L)
    (hb : WeightedBilinear X H U g (rho z) E)
    (hs : ∀ n ≤ X+H, countAt S f n ≤ (multiplicity K:ℝ)*rho z n)
    (ht : ∀ n ≤ X+H, countAt T k n ≤ (multiplicity K:ℝ)*rho z n)
    (h : ∀ u ∈ S, ∀ v ∈ T, g (f u*k v) ≠ 0 → U < f u ∧ U < k v) :
    |∑ u ∈ S, ∑ v ∈ T, g (f u*k v)| ≤ (multiplicity K:ℝ)^2*E := by
  rw [group_pair S T f k hwin h]
  have hB := hb _ _ (normalized_le hs) (normalized_le ht)
  apply le_trans _ (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
  rw [← abs_of_nonneg (sq_nonneg (multiplicity K:ℝ)),← abs_mul]
  refine le_of_eq (congrArg abs ?_)
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro m hm
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro n hn
  rw [normalized,normalized,if_pos (mem_Icc.mp hm).2,
    if_pos (mem_Icc.mp (mem_filter.mp hn).1).2]
  have hp := mult_pos K
  field_simp

end Group

theorem large_le (i : Fin (k+1)) (hk : k < K) (hwin : Window X H g 192 L)
    (hb : WeightedBilinear X H U g (rho z) E)
    (hX : X+H < (z+1)^K) (hn : U*N < X-H) :
    |∑ u ∈ before z N U i, ∑ r ∈ choices z N with U < r, g ((∏ j, u j)*r)| ≤
      (multiplicity K:ℝ)^2*E := by
  refine paired_le (S:=before z N U i) (T:=(choices z N).filter (U < ·))
    (f:=fun v => ∏ j, v j) (k:=id) hwin hb ?_ ?_ ?_
  · exact fun n h => count_tapes (filter_subset _ _) (by simpa using hk.le) (h.trans_lt hX)
  · exact fun n _ => count_single (filter_subset _ _) K n
  · intro v _ r hr hg
    obtain ⟨hr',hu⟩ := mem_filter.mp hr
    refine ⟨?_,hu⟩
    by_contra! ht
    exact hn.not_ge ((mem_Icc.mp (hwin.support _ hg)).1.trans
      (Nat.mul_le_mul ht (mem_choices.mp hr').2.1))

theorem cross_le (i : Fin (k+1)) (hk : k < K) (hwin : Window X H g 192 L)
    (hb : WeightedBilinear X H U g (rho z) E) (hX : X+H < (z+1)^K) :
    |∑ v ∈ tapes z U (Fin (k+1)) with firstLarge U (lead v) i ∧ U < trail v i,
        g (∏ j, v j)| ≤ (multiplicity K:ℝ)^2*E := by
  rw [cross_reindex]
  have hc (p : Fin (k+1) → Prop) [Fintype (Subtype p)] :
      Fintype.card (Subtype p) ≤ K :=
    (Fintype.card_subtype_le p).trans (by simpa using hk)
  refine paired_le (S:=leftTapes z U i) (T:=rightTapes z U i)
    (f:=fun x => ∏ j, x j) (k:=fun y => ∏ j, y j) hwin hb ?_ ?_ ?_
  · exact fun n h => count_tapes (filter_subset _ _) (hc _) (h.trans_lt hX)
  · exact fun n h => count_tapes (filter_subset _ _) (hc _) (h.trans_lt hX)
  · intro x hx y hy _
    have hh := (mem_filter.mp hx).2.1
    rw [front_lead] at hh
    exact ⟨hh,(mem_filter.mp hy).2⟩

end Small
end Erdos470.Elementary.Transfer
end
end

/- ## SmallHarmonic -/
section
/-
# Reciprocal mass in a short logarithmic range

An elementary partial summation inequality retains the difference
of the two endpoint logarithms. The upper sieve bounds every partial
sum in the required range.
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}

lemma log_step {x : ℝ} (hx : 0 < x) : 1/(x+1) ≤ log (x+1) - log x := by
  have hl := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div hx.ne' (by positivity)] at hl
  have he : x/(x+1) - 1 = -(1/(x+1)) := by field_simp; ring
  linarith

lemma partial_recip {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (ha : 1 ≤ A) (hab : A ≤ U)
    (hs : ∀ m : ℕ, A ≤ m → (∑ n ∈ Ioc A m, f n) ≤ C*m) :
    (∑ n ∈ Ioc A U, f n/n) ≤ C*(1 + log (U:ℝ) - log A) := by
  have aux (b : ℕ) (hb : A ≤ b) :
      (∑ n ∈ Ioc A b, f n/n) - (∑ n ∈ Ioc A b, f n)/b ≤ C*(log (b:ℝ)-log A) := by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have hp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hb
      have ht : (∑ n ∈ Ioc A b, f n)/b - (∑ n ∈ Ioc A b, f n)/((b:ℝ)+1) ≤
          C*(log ((b:ℝ)+1)-log b) := by
        calc
          _ = (∑ n ∈ Ioc A b, f n)/b * (1/((b:ℝ)+1)) := by field_simp; ring
          _ ≤ C*(1/((b:ℝ)+1)) := mul_le_mul_of_nonneg_right
            ((div_le_iff₀ hp).mpr (hs b hb)) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (log_step hp) hc
      rw [sum_Ioc_succ_top hb,sum_Ioc_succ_top hb,Nat.cast_add,Nat.cast_one,add_div]
      linarith only [ht,ih]
  have hu : 0 < (U:ℝ) := by exact_mod_cast ha.trans hab
  have ht := (div_le_iff₀ hu).mpr (hs U hab)
  linarith only [ht,aux U hab]

lemma rho_recip (hX : 2 ≤ X) (hδ : 0 < δ) (ha : (X:ℝ)^(4*δ) ≤ A)
    (hab : A ≤ U) :
    (∑ n ∈ Ioc A U, rho ⌊(X:ℝ)^δ⌋₊ n / n) ≤
      (4/(δ*log (X:ℝ))) * (1 + log (U:ℝ) - log A) := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hw := log_pos hx
  have ha' : 1 ≤ A := by
    have ht := (one_le_rpow hx.le (show 0 ≤ 4*δ by positivity)).trans ha
    exact_mod_cast ht
  refine partial_recip (by positivity) ha' hab ?_
  intro m hm
  have ht := rho_at_scale 0 hX hδ le_rfl (ha.trans (Nat.cast_le.mpr hm))
  rw [zero_add] at ht
  apply le_trans _ (ht.trans_eq (by ring))
  exact sum_le_sum_of_subset_of_nonneg
    (fun n hn => mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩)
    (fun _ _ _ => rho_nonneg _ _)

theorem short_recip (hX : 2 ≤ X) (hδ : 0 < δ) (ha : (X:ℝ)^(4*δ) ≤ A)
    (hab : A ≤ U) (hlo : (X:ℝ)^(1/3-6*e) ≤ A)
    (hhi : (U:ℝ) ≤ (X:ℝ)^(1/3+2*e)) (he : 1 ≤ e*log (X:ℝ)) :
    (∑ n ∈ Ioc A U, rho ⌊(X:ℝ)^δ⌋₊ n / n) ≤ 36*e/δ := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hw := log_pos hx
  have hU : 0 < (U:ℝ) := lt_of_lt_of_le (by positivity) (ha.trans (Nat.cast_le.mpr hab))
  have h₁ := log_le_log (by positivity) hlo
  have h₂ := log_le_log hU hhi
  rw [log_rpow (by positivity)] at h₁ h₂
  calc
    _ ≤ _ := rho_recip hX hδ ha hab
    _ ≤ (4/(δ*log (X:ℝ))) * (9*e*log (X:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [h₁,h₂,he]
    _ = _ := by field_simp; ring

end Small
end Erdos470.Elementary.Transfer
end
end

/- ## SmallBad -/
section
/-
# The narrow factor

For a fixed factor r the remaining product lies in an interval of
length at most 8H/r. The upper sieve gives a logarithmic gain on this
interval. Summing over the exceptional coordinate costs O(e/δ).
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}

lemma cover_interval (hH : 3*H < X) (hr : 0 < r) (hr' : r ≤ H) {n : ℕ}
    (hn : r*n ∈ Icc (X-3*H) (X+3*H)) :
    n ∈ Ioc ((X-3*H-1)/r) ((X-3*H-1)/r+(7*H/r+1)) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  rw [Nat.mul_comm r n] at hl hu
  refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hr).mpr (by omega),?_⟩
  have hx := Nat.lt_div_mul_add (a:=X-3*H-1) hr
  have ht := Nat.lt_div_mul_add (a:=7*H) hr
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  omega

lemma cover_length (hX : 2 ≤ X) (hδ : 0 < δ) (hr : 0 < r)
    (hs : (X:ℝ)^(4*δ)*r ≤ H) :
    r ≤ H ∧ (X:ℝ)^(4*δ) ≤ ((7*H/r+1:ℕ):ℝ) ∧
      ((7*H/r+1:ℕ):ℝ) ≤ 8*H/(r:ℝ) := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hr' : r ≤ H := by
    have ht := (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_rpow hx.le (by positivity))).trans hs
    exact_mod_cast ht
  refine ⟨hr',?_,?_⟩
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
    refine hs.trans ?_
    have ht := Nat.lt_div_mul_add (a:=7*H) hr
    have hn : H ≤ (7*H/r+1)*r := by rw [Nat.add_mul,one_mul]; omega
    exact_mod_cast hn
  · rw [le_div_iff₀ (by positivity)]
    have ht := Nat.div_mul_le_self (7*H) r
    have hn : (7*H/r+1)*r ≤ 8*H := by rw [Nat.add_mul,one_mul]; omega
    exact_mod_cast hn

lemma factor_mass (hX : 2 ≤ X) (hδ : 0 < δ) (hk : k ≤ K)
    (hwin : Window X (3*H) g 192 L)
    (hmax : X+3*H < (⌊(X:ℝ)^δ⌋₊+1)^K) (hr : 0 < r)
    (hs : (X:ℝ)^(4*δ)*r ≤ H) (U : ℕ) :
    (∑ v ∈ tapes ⌊(X:ℝ)^δ⌋₊ U (Fin k), |g (r*(∏ j, v j))|) ≤
      (multiplicity K:ℝ) * 6144 * H / (δ*log (X:ℝ)) / r := by
  let z := ⌊(X:ℝ)^δ⌋₊
  let S := tapes z U (Fin k)
  let x := (X-3*H-1)/r
  let t := 7*H/r+1
  let D := (Ioc x (x+t)).filter (· ≤ X+3*H)
  obtain ⟨hr',ht,ht'⟩ := cover_length hX hδ hr hs
  have hsub (v) (_ : v ∈ S) (hg : |g (r*(∏ j, v j))| ≠ 0) : (∏ j, v j) ∈ D := by
    have hn := hwin.support _ (abs_ne_zero.mp hg)
    exact mem_filter.mpr ⟨cover_interval hwin.sep hr hr' hn,
      (Nat.le_mul_of_pos_left _ hr).trans (mem_Icc.mp hn).2⟩
  rw [group_one S (fun v => ∏ j, v j) D (fun n => |g (r*n)|) hsub]
  have hp := mult_pos K
  have hw := log_pos (by exact_mod_cast hX : 1 < (X:ℝ))
  calc
    _ ≤ (multiplicity K:ℝ)*192 * (∑ n ∈ D, rho z n) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro n hn
      have hb := count_tapes (A:=S) (N:=U) (z:=z) (subset_refl _)
        (by simpa using hk) ((mem_filter.mp hn).2.trans_lt hmax)
      exact (mul_le_mul hb (hwin.size _) (abs_nonneg _)
        (mul_nonneg hp.le (rho_nonneg _ _))).trans_eq (by ring)
    _ ≤ (multiplicity K:ℝ)*192 * (4*t/(δ*log (X:ℝ))) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => rho_nonneg _ _)).trans
        (rho_at_scale x hX hδ le_rfl ht)) (by positivity)
    _ ≤ (multiplicity K:ℝ)*192 * (4*(8*H/(r:ℝ))/(δ*log (X:ℝ))) := by
      unfold t
      gcongr
    _ = _ := by ring

/-- Numerical conditions used by the finite grouping argument. -/
structure Bounds (X H K U A N : ℕ) (δ e : ℝ) : Prop where
  x : 2 ≤ X
  h : 0 < H
  delta : 0 < δ
  width : 1 ≤ e*log (X:ℝ)
  upper : X+3*H < (⌊(X:ℝ)^δ⌋₊+1)^K
  uf : 1 ≤ U
  un : U ≤ N
  long : U*N < X-3*H
  short : A*U*U < X-3*H
  sieve : (X:ℝ)^(4*δ)*U ≤ H
  start : (X:ℝ)^(4*δ) ≤ A
  au : A ≤ U
  lo : (X:ℝ)^(1/3-6*e) ≤ A
  hi : (U:ℝ) ≤ (X:ℝ)^(1/3+2*e)

def bandCost (X H K : ℕ) (δ e : ℝ) :=
  (multiplicity K:ℝ)*6144*H/(δ*log (X:ℝ)) * (36*e/δ)

theorem Bounds.narrow_le (b : Bounds X H K U A N δ e) (i : Fin (k+1))
    (hk : k < K) (hwin : Window X (3*H) g 192 L) :
    |∑ v ∈ tapes ⌊(X:ℝ)^δ⌋₊ U (Fin (k+1)) with
        firstLarge U (lead v) i ∧ trail v i ≤ U, g (∏ j, v j)| ≤ bandCost X H K δ e := by
  let z := ⌊(X:ℝ)^δ⌋₊
  let D := (choices z U).filter fun r => A < r
  let c := (multiplicity K:ℝ)*6144*H/(δ*log (X:ℝ))
  have hx : 1 < (X:ℝ) := by exact_mod_cast b.x
  have hw := log_pos hx
  have hd := b.delta
  have hc : 0 ≤ c := by unfold c; positivity
  have hsub : D ⊆ Ioc A U := by
    intro r hr
    exact mem_Ioc.mpr ⟨(mem_filter.mp hr).2,(mem_choices.mp (mem_filter.mp hr).1).2.1⟩
  refine (narrow_cross z i b.uf (fun n hg => b.short.trans_le
    (mem_Icc.mp (hwin.support n hg)).1)).trans ?_
  calc
    _ ≤ c * ∑ r ∈ D, rho z r / r := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro r hr
      obtain ⟨hp,hu,hr'⟩ := mem_choices.mp (mem_filter.mp hr).1
      have hs := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu)
        (by positivity : 0 ≤ (X:ℝ)^(4*δ))).trans b.sieve
      rw [rho,if_pos hr',← mul_div_assoc,mul_one]
      exact factor_mass b.x hd hk.le hwin b.upper (by omega) hs U
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => div_nonneg (rho_nonneg _ _) (by positivity))).trans
      (short_recip b.x hd b.start b.au b.lo b.hi b.width)) hc

end Small
end Erdos470.Elementary.Transfer
end
end

/- ## SmallFinite -/
section
/-
# Finite transfer from rough bilinear cancellation

At most two bilinear sums and one narrow-factor error are needed per
position. Both the geometric width and the requested bilinear accuracy
are e, so the final bound is linear in e.
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}

lemma unscale (z N k H : ℕ) (g : ℕ → ℝ) :
    ‖multilinear z N k (rescale H g)‖ =
      |∑ v ∈ tapes z N (Fin k), g (∏ j, v j)| / H := by
  simp only [multilinear,rescale,← sum_div,← Complex.ofReal_sum,norm_div,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_natCast]

lemma Bounds.real_sum (b : Bounds X H K U A N δ e)
    (hwin : Window X (3*H) g 192 L)
    (hb : WeightedBilinear X (3*H) U g (rho ⌊(X:ℝ)^δ⌋₊) E)
    (hk : k < K) :
    |∑ v ∈ tapes ⌊(X:ℝ)^δ⌋₊ N (Fin (k+1)), g (∏ j, v j)| ≤
      ((k:ℝ)+1) * (2*(multiplicity K:ℝ)^2*E + bandCost X H K δ e) := by
  let z := ⌊(X:ℝ)^δ⌋₊
  have hzero : ∀ n ≤ U, g n = 0 := by
    intro n hn
    by_contra hg
    have hn' := (mem_Icc.mp (hwin.support _ hg)).1
    exact b.long.not_ge (hn'.trans (hn.trans (Nat.le_mul_of_pos_right _ (b.uf.trans b.un))))
  rw [split_large_real b.un,split_cross z k hzero,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : ((k:ℝ)+1) * (2*(multiplicity K:ℝ)^2*E + bandCost X H K δ e) =
      ∑ _ : Fin (k+1), (2*(multiplicity K:ℝ)^2*E + bandCost X H K δ e) := by simp [mul_add]
  rw [he]
  refine sum_le_sum ?_
  intro i _
  refine (abs_add_le _ _).trans ?_
  have hl := large_le i hk hwin hb b.upper b.long
  have hc := cross_le i hk hwin hb b.upper
  have hn := b.narrow_le i hk hwin
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hc hn)) hl).trans_eq (by ring)

def multiplier (K : ℕ) (δ : ℝ) :=
  (K:ℝ) * (6*(multiplicity K:ℝ)^2 + (multiplicity K:ℝ)*6144*36/δ^2)

lemma multiplier_pos (hK : 1 ≤ K) (δ : ℝ) : 0 < multiplier K δ := by
  have hp := mult_pos K
  unfold multiplier
  positivity

theorem Bounds.finite (b : Bounds X H K U A N δ e) (he : 0 < e)
    (hwin : Window X (3*H) g 192 L)
    (hb : WeightedBilinear X (3*H) U g (rho ⌊(X:ℝ)^δ⌋₊)
      (e*((3*H:ℕ):ℝ)/log (X:ℝ))) (hk : k < K) :
    log (X:ℝ) * ‖multilinear ⌊(X:ℝ)^δ⌋₊ N (k+1) (rescale H g)‖ ≤ multiplier K δ * e := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast b.x
  have hw := log_pos hx
  have hh := b.h
  have hd := b.delta
  rw [unscale]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (b.real_sum hwin hb hk) (by positivity)) hw.le)
  have hc : (k:ℝ)+1 ≤ K := by exact_mod_cast hk
  unfold multiplier bandCost
  push_cast
  calc
    _ = ((k:ℝ)+1) * (6*(multiplicity K:ℝ)^2 + (multiplicity K:ℝ)*6144*36/δ^2) * e := by
      field_simp
      ring
    _ ≤ _ := by gcongr

end Small
end Erdos470.Elementary.Transfer
end
end

/- ## SmallGrowth -/
section
/-
# Scales for the first-crossing decomposition

Use U = floor(X^(1/3+2e)) and A = floor(X^(1/3-5e)). A product
outside the band cannot reach the support when its prefix before
the marked position and its suffix both have product at most U.
The majorant level is floor(X^(e/2000)).
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}

lemma floor_above {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^a ≤ (⌊(X:ℝ)^b⌋₊:ℝ) := by
  filter_upwards [ev_smaller hab 2,ev_pow_one] with X h hx
  linarith only [one_le_rpow hx.le ha,Nat.lt_floor_add_one ((X:ℝ)^b),h]

lemma floor_level {κ : ℝ} (hκ : 0 < κ) (T : ℕ) :
    ∀ᶠ X : ℕ in atTop, T ≤ ⌊(X:ℝ)^κ⌋₊ ∧ logScale X ≤ (⌊(X:ℝ)^κ⌋₊:ℝ) := by
  have hp : 0 < κ/4 := by positivity
  filter_upwards [floor_above (by positivity : 0 ≤ κ/2) (by linarith : κ/2 < κ),
    ev_smaller (by linarith : κ/4 < κ/2) 5,ev_log_pow hp,ev_pow hκ T,ev_pow_one,
    ev_log 1] with X h₁ h₂ h₃ ht hx hw
  refine ⟨Nat.le_floor ht,?_⟩
  have he := log_le_log (by positivity : 0 < 2*(X:ℝ)+2)
    (by linarith : 2*(X:ℝ)+2 ≤ 4*X)
  rw [log_mul (by norm_num) (by positivity)] at he
  unfold logScale
  linarith only [hw,he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),h₁,h₂,h₃]

lemma ev_range (he : 0 < e) (T : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H, onScale X H e →
      BilinearRange X (3*H) ⌊(X:ℝ)^(1/3+2*e)⌋₊ ⌊(X:ℝ)^(e/2000)⌋₊ T := by
  filter_upwards [eventually_ge_atTop 3,ev_pow_one,
    floor_level (by positivity : 0 < e/2000) T,
    floor_above (by positivity : 0 ≤ 1/3+3*e/2) (by linarith : 1/3+3*e/2 < 1/3+2*e),
    ev_smaller (by linarith : 2/3-e/2 < 1) 6,
    ev_smaller (by linarith : e/4 + (2/3-e/2)*3 < 2) 27] with X hx' hx ht hu hs hc
  intro H hH
  have hh : 6*(H:ℝ) ≤ X := by
    rw [Real.rpow_one] at hs
    exact (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ) ≤ 6)).trans hs
  have hr : ((⌊(X:ℝ)^(e/2000)⌋₊:ℝ))^500 ≤ (X:ℝ)^(e/4) := by
    apply (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _).trans
    rw [pow_cast (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx.le (by push_cast; linarith)
  refine ⟨hx',?_,ht.1,ht.2,?_,?_⟩
  · rw [← Nat.mul_assoc]
    exact_mod_cast hh
  · have h : ((⌊(X:ℝ)^(e/2000)⌋₊:ℝ))^500*X ≤
        (⌊(X:ℝ)^(1/3+2*e)⌋₊:ℝ)*(H:ℝ) := by
      refine (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg X)).trans
        (le_trans ?_ (mul_le_mul hu hH.1 (by positivity) (by positivity)))
      rw [← Real.rpow_add (by positivity),← Real.rpow_add_one (by positivity : (X:ℝ) ≠ 0)]
      exact rpow_le_rpow_of_exponent_le hx.le (by linarith)
    rw [← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul] at h
    exact (Nat.cast_le.mp h).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left H (by decide)))
  · have h : ((⌊(X:ℝ)^(e/2000)⌋₊:ℝ))^500*(3*(H:ℝ))^3 ≤ (X:ℝ)^2 := by
      calc
        _ ≤ (X:ℝ)^(e/4)*(3*(X:ℝ)^(2/3-e/2))^3 := by
          have := hH.2
          gcongr
        _ = 27*(X:ℝ)^(e/4+(2/3-e/2)*3) := by
          rw [mul_pow,pow_cast (by positivity : 0 ≤ (X:ℝ)),Real.rpow_add (by positivity)]
          push_cast
          ring
        _ ≤ _ := by simpa using hc
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    exact h

lemma ev_bounds (he : 0 < e) (he' : e ≤ 0.001)
    (hδ : 0 < δ) (hδ' : δ ≤ 0.001) (hK : 1 ≤ K) (hnum : (K:ℝ)*δ = 2) :
    ∀ᶠ X : ℕ in atTop, ∀ H, onScale X H e → 2*(3*H) ≤ X →
      Bounds X H K ⌊(X:ℝ)^(1/3+2*e)⌋₊ ⌊(X:ℝ)^(1/3-5*e)⌋₊
        ⌊(X:ℝ)^(0.64:ℝ)⌋₊ δ e := by
  filter_upwards [eventually_ge_atTop 2,ev_pow_one,ev_log (1/e),
    floor_above (by linarith : 0 ≤ 1/3-6*e) (by linarith : 1/3-6*e < 1/3-5*e),
    ev_smaller (by linarith : 1/3+2*e+0.64 < 1) 3,
    ev_smaller (by linarith : 1/3-5*e+(1/3+2*e)+(1/3+2*e) < 1) 3]
    with X hX hx hw ha hs ht
  intro H hH hsep
  have hh : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hH.1
  have hu := Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^(1/3+2*e))
  have hminor {n : ℕ} (hn : 3*(n:ℝ) ≤ X) : n < X-3*H := by
    have hn' : 3*n ≤ X := by exact_mod_cast hn
    omega
  rw [Real.rpow_one] at hs ht
  refine ⟨hX,Nat.cast_pos.mp hh,hδ,?_,?_,?_,?_,hminor ?_,hminor ?_,?_,?_,?_,ha,hu⟩
  · rw [div_le_iff₀ he,mul_comm] at hw
    exact hw
  · refine lt_of_le_of_lt ?_ (floor_pow_lower hx hK hnum)
    exact (show X+3*H ≤ 2*X by omega).trans (by rw [sq]; gcongr)
  · exact Nat.floor_pos.mpr (one_le_rpow hx.le (by positivity))
  · exact Nat.floor_mono (rpow_le_rpow_of_exponent_le hx.le (by linarith))
  · rw [Nat.cast_mul]
    rw [Real.rpow_add (by positivity)] at hs
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hu
      (Nat.floor_le (by positivity)) (by positivity) (by positivity)) (by norm_num)) hs
  · rw [Nat.cast_mul,Nat.cast_mul]
    rw [Real.rpow_add (by positivity),Real.rpow_add (by positivity)] at ht
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul (Nat.floor_le (by positivity)) hu (by positivity) (by positivity))
        hu (by positivity) (by positivity)) (by norm_num)) ht
  · apply le_trans _ hH.1
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [← Real.rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith)
  · exact (rpow_le_rpow_of_exponent_le hx.le (by linarith : 4*δ ≤ 1/3-6*e)).trans ha
  · exact Nat.floor_mono (rpow_le_rpow_of_exponent_le hx.le (by linarith))

end Small
end Erdos470.Elementary.Transfer
end
end

/- ## ShiftDensity -/
section
/-
# Shift densities and the fourth power of sieve coefficients

The mean square of the shift density is controlled by the fourth
power sum in Majorant. The proof works directly with divisor sums.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary

variable {R X H : ℕ} {c : ℕ → ℝ} {C : ℝ}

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
  have hs : ((↑(x+T : ℕ) : ℝ) / m) = (x : ℝ) / m + (T : ℝ) / m := by
    rw [Nat.cast_add, add_div]
  have lo (b : ℕ) : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / m := Nat.cast_div_le
  rw [split, abs_le]
  constructor <;> linarith only [hs, lo x, lo (x + T),
    PrimeReduction.Lattice.quotient_upper x hm,
    PrimeReduction.Lattice.quotient_upper (x+T) hm]

private lemma divisor_average {ι : Type} (s : Finset ι) (d : ι → ℕ) (w : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) (x T : ℕ) :
    (∑ n ∈ Ioc x (x+T), ∑ i ∈ s, if d i ∣ n then w i else 0) ≤
      T * (∑ i ∈ s, w i / d i) + ∑ i ∈ s, |w i| := by
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have he := mul_le_mul_of_nonneg_right (count_multiples x T (hd i hi)) (abs_nonneg (w i))
  rw [← abs_mul, sub_mul, sum_mul, one_mul] at he
  simp only [ite_mul, one_mul,zero_mul] at he
  rw [show T*(w i/d i) = ((T:ℝ)/d i)*w i by ring]
  linarith only [(abs_le.mp he).2]

theorem Majorant.interval (h : Majorant R c C) (x T : ℕ) :
    ∑ n ∈ Ioc x (x+T), divisorSum R c n ≤ T*C + R := by
  simp only [divisorSum, sum_filter]
  exact (divisor_average (Icc 1 R) id c (fun _ hi => (mem_Icc.mp hi).1) x T).trans
    (add_le_add (mul_le_mul_of_nonneg_left h.mean (Nat.cast_nonneg _)) h.mass)

theorem Majorant.upper (h : Majorant R c C) (n : ℕ) : divisorSum R c n ≤ R :=
  (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans h.mass))

def divisorPairs (R : ℕ) := Icc 1 R ×ˢ Icc 1 R

abbrev shiftGcd (p : ℕ × ℕ) := p.1.gcd p.2
abbrev shiftPeriod (p : ℕ × ℕ) := p.1.lcm p.2

def pairCoeff (c : ℕ → ℝ) (p : ℕ × ℕ) := c p.1*c p.2

def shiftCoeff (c : ℕ → ℝ) (p : ℕ × ℕ) := pairCoeff c p / shiftPeriod p

def shiftDensity (R : ℕ) (c : ℕ → ℝ) (a : ℕ) :=
  ∑ p ∈ divisorPairs R, if shiftGcd p ∣ a then shiftCoeff c p else 0

variable {p z : ℕ × ℕ}

theorem pair_sides (hp : p ∈ divisorPairs R) :
    (1 ≤ p.1 ∧ p.1 ≤ R) ∧ (1 ≤ p.2 ∧ p.2 ≤ R) := by
  simpa only [divisorPairs, mem_product, mem_Icc] using hp

theorem shiftPeriod_bounds (hp : p ∈ divisorPairs R) :
    1 ≤ shiftPeriod p ∧ shiftPeriod p ≤ R^2 := by
  obtain ⟨⟨hl,hu⟩,⟨hl',hu'⟩⟩ := pair_sides hp
  rw [sq]
  exact ⟨Nat.lcm_pos hl hl', (Nat.lcm_le_mul hl hl').trans (Nat.mul_le_mul hu hu')⟩

theorem shiftGcd_mem (hp : p ∈ divisorPairs R) : shiftGcd p ∈ Icc 1 R := by
  obtain ⟨⟨hl,hu⟩,_⟩ := pair_sides hp
  exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hl,(Nat.gcd_le_left _ hl).trans hu⟩

theorem Majorant.pair_mass (h : Majorant R c C) :
    ∑ p ∈ divisorPairs R, |pairCoeff c p| ≤ (R:ℝ)^2 := by
  have he := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h.mass 2
  simpa only [pairCoeff, divisorPairs, sum_product, abs_mul, sq, sum_mul_sum] using he

theorem Majorant.shift_mass (h : Majorant R c C) :
    ∑ p ∈ divisorPairs R, |shiftCoeff c p| ≤ (R:ℝ)^2 := by
  apply le_trans _ h.pair_mass
  refine sum_le_sum fun p hp => ?_
  rw [shiftCoeff, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (shiftPeriod p))]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast (shiftPeriod_bounds hp).1)

theorem Majorant.shift_upper (h : Majorant R c C) (a : ℕ) :
    |shiftDensity R c a| ≤ (R:ℝ)^2 := by
  rw [shiftDensity, ← sum_filter]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans h.shift_mass)

private def pairMean (c : ℕ → ℝ) (p : ℕ × ℕ) :=
  (c p.1 / p.1) * (c p.2 / p.2)

private lemma shiftCoeff_eq (hp : p ∈ divisorPairs R) :
    shiftCoeff c p = pairMean c p * shiftGcd p := by
  have h₁ : 0 < (p.1:ℝ) := by exact_mod_cast (pair_sides hp).1.1
  have h₂ : 0 < (p.2:ℝ) := by exact_mod_cast (pair_sides hp).2.1
  have h₃ : 0 < (shiftPeriod p:ℝ) := by exact_mod_cast (shiftPeriod_bounds hp).1
  have he : (shiftGcd p:ℝ)*shiftPeriod p = (p.1:ℝ)*p.2 := by
    exact_mod_cast Nat.gcd_mul_lcm _ _
  unfold shiftCoeff pairMean pairCoeff
  rw [div_eq_iff h₃.ne', mul_assoc, he]
  field_simp

private lemma main_entry (hp : p ∈ divisorPairs R) (hz : z ∈ divisorPairs R) :
    shiftCoeff c p * shiftCoeff c z / (shiftGcd p).lcm (shiftGcd z) =
      pairMean c p * pairMean c z * ((shiftGcd p).gcd (shiftGcd z):ℝ) := by
  have hm : 0 < ((shiftGcd p).lcm (shiftGcd z):ℝ) := by
    exact_mod_cast Nat.lcm_pos (mem_Icc.mp (shiftGcd_mem hp)).1 (mem_Icc.mp (shiftGcd_mem hz)).1
  have he : ((shiftGcd p).gcd (shiftGcd z):ℝ)*(shiftGcd p).lcm (shiftGcd z) =
      (shiftGcd p:ℝ)*shiftGcd z := by exact_mod_cast Nat.gcd_mul_lcm _ _
  rw [shiftCoeff_eq hp, shiftCoeff_eq hz, div_eq_iff hm.ne', mul_assoc (_ * _), he]
  ring

private lemma gcd_total (hp : p ∈ divisorPairs R) (z : ℕ × ℕ) :
    ((shiftGcd p).gcd (shiftGcd z):ℝ) = ∑ r ∈ Icc 1 R,
      if r ∣ shiftGcd p ∧ r ∣ shiftGcd z then (r.totient:ℝ) else 0 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (shiftGcd_mem hp)
  let w := (shiftGcd p).gcd (shiftGcd z)
  have hw : 0 < w := Nat.gcd_pos_of_pos_left _ h₁
  have hu : w ≤ R := (Nat.gcd_le_left _ h₁).trans h₂
  have hf : (Icc 1 R).filter (· ∣ w) = w.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,hw.ne'⟩
    · rintro ⟨hd,hn⟩
      exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,hn⟩),
        (Nat.le_of_dvd hw hd).trans hu⟩,hd⟩
  simp only [← Nat.dvd_gcd_iff]
  rw [← sum_filter, hf, ← Nat.cast_sum, Nat.sum_totient]

private lemma mean_multiples (R : ℕ) (c : ℕ → ℝ) (r : ℕ) :
    ∑ p ∈ divisorPairs R with r ∣ shiftGcd p, pairMean c p = (atDenom R c r)^2 := by
  simp only [atDenom, sq, sum_filter, divisorPairs, sum_product, sum_mul_sum, shiftGcd,
    Nat.dvd_gcd_iff, pairMean]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : r ∣ i <;> by_cases hj : r ∣ j <;> simp [hi,hj]

/-- Averaging the square of the shift density over a period gives the
totient-weighted fourth moment of the original divisor coefficients. -/
theorem shift_main (R : ℕ) (c : ℕ → ℝ) :
    ∑ p ∈ divisorPairs R, ∑ z ∈ divisorPairs R,
      shiftCoeff c p * shiftCoeff c z / (shiftGcd p).lcm (shiftGcd z) = energy R c := by
  calc
    _ = ∑ p ∈ divisorPairs R, ∑ r ∈ Icc 1 R, ∑ z ∈ divisorPairs R,
      if r ∣ shiftGcd p ∧ r ∣ shiftGcd z then
        pairMean c p * pairMean c z * (r.totient:ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z hz => ?_
      rw [main_entry hp hz, gcd_total hp z, mul_sum]
      simp only [mul_ite, mul_zero]
    _ = ∑ r ∈ Icc 1 R, (∑ p ∈ divisorPairs R with r ∣ shiftGcd p, pairMean c p)^2 *
        (r.totient:ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sq, sum_filter, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      by_cases hp : r ∣ shiftGcd p <;> by_cases hz : r ∣ shiftGcd z <;> simp [hp,hz]
    _ = _ := by
      unfold energy
      refine sum_congr rfl fun r _ => ?_
      rw [mean_multiples]
      ring

theorem Majorant.shift_interval (h : Majorant R c C) (x T : ℕ) :
    ∑ a ∈ Ioc x (x+T), (shiftDensity R c a)^2 ≤ T*C + (R:ℝ)^4 := by
  let S := divisorPairs R ×ˢ divisorPairs R
  let w (p : (ℕ × ℕ) × (ℕ × ℕ)) := shiftCoeff c p.1 * shiftCoeff c p.2
  let d (p : (ℕ × ℕ) × (ℕ × ℕ)) := (shiftGcd p.1).lcm (shiftGcd p.2)
  have hd (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ S) : 0 < d p :=
    Nat.lcm_pos (mem_Icc.mp (shiftGcd_mem (mem_product.mp hp).1)).1
      (mem_Icc.mp (shiftGcd_mem (mem_product.mp hp).2)).1
  have hsum (a : ℕ) : (shiftDensity R c a)^2 = ∑ p ∈ S, if d p ∣ a then w p else 0 := by
    simp only [S,d,w,shiftDensity,sq,sum_mul_sum,sum_product,Nat.lcm_dvd_iff]
    refine sum_congr rfl fun p _ => sum_congr rfl fun z _ => ?_
    by_cases hp : shiftGcd p ∣ a <;> by_cases hz : shiftGcd z ∣ a <;> simp [hp,hz]
  have hmain : ∑ p ∈ S, w p / d p ≤ C := by
    simp only [S,w,d,sum_product,shift_main]
    exact h.fourth
  have herr : ∑ p ∈ S, |w p| ≤ (R:ℝ)^4 := by
    simp only [S,w,sum_product,abs_mul,← sum_mul,← mul_sum]
    rw [← sq, show 4 = (2:ℕ)*2 by decide, pow_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h.shift_mass 2
  simp_rw [hsum]
  exact (divisor_average S d w hd x T).trans
    (add_le_add (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)) herr)

theorem Majorant.shift_square {A : ℕ} (h : Majorant R c C) (hA : R^4 ≤ A) :
    ∑ a ∈ Icc 1 A, (shiftDensity R c a)^2 ≤ (C+1)*A := by
  have he := h.shift_interval 0 A
  rw [zero_add, show Ioc 0 A = Icc 1 A by ext; simp only [mem_Icc, mem_Ioc]; omega] at he
  exact he.trans (by linarith only [show (R:ℝ)^4 ≤ A by exact_mod_cast hA])

end Erdos470.Elementary
end
end

/- ## ShiftCRT -/
section
/-
# Common residue classes for two translated divisor conditions

Each compatible pair d,e gives exactly one residue modulo lcm(d,e).
The residue choice is explicit and works also for noncoprime moduli.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary

variable {R u d e a m i j : ℕ} {p : ℕ × ℕ} {c : ℕ → ℝ} {C : ℝ}

/-- The first nonnegative offset t with m+t congruent to i modulo u. -/
def residueOffset (u m i : ℕ) := (i + (u-1)*m) % u

theorem residueOffset_lt (hu : 1 ≤ u) (m i : ℕ) : residueOffset u m i < u :=
  Nat.mod_lt _ hu

theorem residueOffset_spec (hu : 1 ≤ u) (m i : ℕ) :
    m + residueOffset u m i ≡ i [MOD u] := by
  apply ((Nat.mod_modEq _ _).add_left m).trans
  have he : m + (i + (u-1)*m) = i + u*m := by
    rw [← show u-1+1 = u by omega] -- avoid subtraction in the modular equality
    simp
    ring
  rw [he]
  exact Nat.add_mul_mod_self_left _ _ _

theorem modEq_lcm : i ≡ j [MOD d.lcm e] ↔ i ≡ j [MOD d] ∧ i ≡ j [MOD e] := by
  constructor
  · intro h
    exact ⟨h.of_dvd (Nat.dvd_lcm_left _ _),h.of_dvd (Nat.dvd_lcm_right _ _)⟩
  · rintro ⟨hd,he⟩
    rcases le_total i j with h|h
    · exact (Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
        ((Nat.modEq_iff_dvd' h).mp hd) ((Nat.modEq_iff_dvd' h).mp he))
    · exact ((Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
        ((Nat.modEq_iff_dvd' h).mp hd.symm) ((Nat.modEq_iff_dvd' h).mp he.symm))).symm

def compatible (R a : ℕ) := (divisorPairs R).filter (fun p => shiftGcd p ∣ a)

def crtResidue (p : ℕ × ℕ) (a : ℕ) :=
  if h : shiftGcd p ∣ a then residueOffset (shiftPeriod p) a
    (Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr h)).val else 0

theorem crtResidue_spec (hp : p ∈ compatible R a) :
    p.1 ∣ crtResidue p a ∧ p.2 ∣ crtResidue p a + a := by
  obtain ⟨hp,hg⟩ := mem_filter.mp hp
  have hu := (shiftPeriod_bounds hp).1
  let z := Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr hg)
  have he : crtResidue p a = residueOffset (shiftPeriod p) a z.val := dif_pos hg
  rw [he, Nat.add_comm _ a, ← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
  obtain ⟨hd,he'⟩ := modEq_lcm.mp (residueOffset_spec hu a z.val)
  refine ⟨Nat.ModEq.add_left_cancel' a ?_, he'.trans z.property.2⟩
  rw [Nat.add_zero]
  exact hd.trans z.property.1

theorem crtResidue_iff (hp : p ∈ divisorPairs R) (a m : ℕ) :
    p.1 ∣ m ∧ p.2 ∣ m+a ↔
      shiftGcd p ∣ a ∧ m ≡ crtResidue p a [MOD shiftPeriod p] := by
  constructor
  · rintro ⟨hd,he⟩
    have hg : shiftGcd p ∣ a := (Nat.dvd_add_iff_right
      (dvd_trans (Nat.gcd_dvd_left _ _) hd)).mpr (dvd_trans (Nat.gcd_dvd_right _ _) he)
    obtain ⟨hi,hj⟩ := crtResidue_spec (mem_filter.mpr ⟨hp,hg⟩ : p ∈ compatible R a)
    refine ⟨hg,modEq_lcm.mpr ⟨?_,Nat.ModEq.add_right_cancel' a ?_⟩⟩
    · exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hi).symm
    · exact (Nat.modEq_zero_iff_dvd.mpr he).trans (Nat.modEq_zero_iff_dvd.mpr hj).symm
  · rintro ⟨hg,h⟩
    obtain ⟨hi,hj⟩ := crtResidue_spec (mem_filter.mpr ⟨hp,hg⟩ : p ∈ compatible R a)
    obtain ⟨hd,he⟩ := modEq_lcm.mp h
    exact ⟨Nat.modEq_zero_iff_dvd.mp (hd.trans (Nat.modEq_zero_iff_dvd.mpr hi)),
      Nat.modEq_zero_iff_dvd.mp ((he.add_right a).trans (Nat.modEq_zero_iff_dvd.mpr hj))⟩

def resSum (s : Finset ℕ) (u i : ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ s with m ≡ i [MOD u], f m

theorem pair_expand (c : ℕ → ℝ) (R m a : ℕ) :
    divisorSum R c m * divisorSum R c (m+a) =
      ∑ p ∈ compatible R a, if m ≡ crtResidue p a [MOD shiftPeriod p]
        then pairCoeff c p else 0 := by
  rw [divisorSum,divisorSum,sum_filter,sum_filter,sum_mul_sum,← sum_product',
    compatible,sum_filter]
  unfold divisorPairs
  refine sum_congr rfl fun p hp => ?_
  have he := crtResidue_iff hp a m
  simp only [pairCoeff,ite_mul,mul_ite,mul_zero,zero_mul,← ite_and,and_comm.trans he]

theorem shiftDensity_compatible (R a : ℕ) (c : ℕ → ℝ) :
    shiftDensity R c a = ∑ p ∈ compatible R a, pairCoeff c p / shiftPeriod p := by
  rw [shiftDensity,compatible,sum_filter]
  rfl

theorem Majorant.compatible_mass (hc : Majorant R c C) (a : ℕ) :
    ∑ p ∈ compatible R a, |pairCoeff c p| ≤ (R:ℝ)^2 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
    hc.pair_mass

end Erdos470.Elementary
end
end

/- ## WeightedFourth -/
section
/-
# Two Cauchy inequalities with a nonnegative divisor weight

Distribute a square root of each weight to the fourth moment. The
coefficient cost is then the mass of a short interval or of a pair
of nearby columns.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction

variable {X H M U R : ℕ} {C : ℝ} {g a b w c : ℕ → ℝ}

def wProduct (X H : ℕ) (g w : ℕ → ℝ) (m n : ℕ) :=
  Real.sqrt (w m) * Real.sqrt (w n) * productWeight X H g m n

def wMoment (X H M : ℕ) (g w : ℕ → ℝ) :=
  fourth (Ico M (2*M)) (Icc 1 (X+H)) (wProduct X H g w)

theorem wProduct_support {m n : ℕ} (h : wProduct X H g w m n ≠ 0) :
    m*n ∈ Icc (X-H) (X+H) :=
  productWeight_support (mul_ne_zero_iff.mp h).2

private def scaled (w a : ℕ → ℝ) (m : ℕ) := a m / Real.sqrt (w m)

private lemma scaled_mul (ha : ∀ m, |a m| ≤ w m) (m : ℕ) :
    scaled w a m * Real.sqrt (w m) = a m := by
  rcases ((abs_nonneg _).trans (ha m)).eq_or_lt with he|he
  · have hm : a m = 0 := abs_nonpos_iff.mp ((ha _).trans_eq he.symm)
    simp [scaled,hm]
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr he).ne'

private lemma scaled_sq (ha : ∀ m, |a m| ≤ w m) (m : ℕ) :
    scaled w a m ^ 2 ≤ w m := by
  have h0 := (abs_nonneg _).trans (ha m)
  rw [scaled,div_pow,Real.sq_sqrt h0]
  rcases h0.eq_or_lt with he|he
  · simp [← he]
  rw [div_le_iff₀ he,← sq]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha m) 2

private lemma row_expansion (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :
    (∑ m ∈ s, (∑ n ∈ t, b n * w m n)^2) =
    ∑ p ∈ t ×ˢ t, (b p.1 * b p.2) * ∑ m ∈ s, w m p.1 * w m p.2 := by
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := t ×ˢ t)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun n _ => sum_congr rfl fun v _ => ?_
  ring

theorem wRectangular {s t : Finset ℕ} {k : ℕ → ℕ → ℝ}
    (ha : ∀ m, |a m| ≤ w m) (hb : ∀ n, |b n| ≤ w n)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ m ∈ s, ∀ n ∈ t, ∀ v ∈ t, k m n ≠ 0 → k m v ≠ 0 → (n,v) ∈ P) :
    |∑ m ∈ s, ∑ n ∈ t, a m * b n * k m n| ^ 4 ≤
    (∑ m ∈ s, w m)^2 * (∑ p ∈ P, w p.1 * w p.2) *
      fourth s t (fun m n => Real.sqrt (w m) * Real.sqrt (w n) * k m n) := by
  let y (m n : ℕ) := Real.sqrt (w m) * Real.sqrt (w n) * k m n
  let v (p : ℕ × ℕ) := ∑ m ∈ s, y m p.1 * y m p.2
  let b₂ (p : ℕ × ℕ) := scaled w b p.1 * scaled w b p.2
  have hw (i : ℕ) : 0 ≤ w i := (abs_nonneg _).trans (ha i)
  have hb₂ (p : ℕ × ℕ) : (b₂ p)^2 ≤ w p.1 * w p.2 := by
    rw [show b₂ p = _ from rfl,mul_pow]
    exact mul_le_mul (scaled_sq hb _) (scaled_sq hb _) (sq_nonneg _) (hw _)
  have hfirst :
      (∑ m ∈ s, ∑ n ∈ t, a m * b n * k m n)^2 ≤
        (∑ m ∈ s, w m) * ∑ m ∈ s, (∑ n ∈ t, scaled w b n * y m n)^2 := by
    have he : ∑ m ∈ s, ∑ n ∈ t, a m * b n * k m n =
        ∑ m ∈ s, scaled w a m * ∑ n ∈ t, scaled w b n * y m n := by
      simp only [mul_sum]
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
      calc
        _ = (scaled w a m * Real.sqrt (w m)) * (scaled w b n * Real.sqrt (w n)) * k m n :=
          by rw [scaled_mul ha, scaled_mul hb]
        _ = _ := by unfold y; ring
    rw [he]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right
      (sum_le_sum fun i _ => scaled_sq ha i) (sum_nonneg fun _ _ => sq_nonneg _))
  have he : (∑ m ∈ s, (∑ n ∈ t, scaled w b n * y m n)^2) =
      ∑ p ∈ (t ×ˢ t) ∩ P, b₂ p * v p := by
    rw [row_expansion]
    symm
    apply sum_subset inter_subset_left
    intro p hp h
    obtain ⟨hn,hv⟩ := mem_product.mp hp
    suffices v p = 0 by rw [this,mul_zero]
    refine sum_eq_zero fun m hm => ?_
    by_contra hne
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
    exact h (mem_inter.mpr ⟨hp,hP m hm p.1 hn p.2 hv
      (mul_ne_zero_iff.mp h₁).2 (mul_ne_zero_iff.mp h₂).2⟩)
  have hsecond : (∑ p ∈ (t ×ˢ t) ∩ P, b₂ p * v p)^2 ≤
      (∑ p ∈ P, w p.1 * w p.2) * fourth s t y := by
    refine (sum_mul_sq_le_sq_mul_sq _ b₂ v).trans ?_
    apply mul_le_mul _ _ (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => mul_nonneg (hw _) (hw _))
    · exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => sq_nonneg _)).trans (sum_le_sum fun _ _ => hb₂ _)
    rw [fourth, ← sum_product']
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => sq_nonneg _)
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs]
  apply (pow_le_pow_left₀ (sq_nonneg _) hfirst 2).trans
  rw [mul_pow, he, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsecond (sq_nonneg _)

/-- Pairs within distance d, with the first coordinate between 1 and L. -/
private def pairs (L d : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 L ×ˢ Icc 1 (L+d)).filter fun p =>
    p.1 ≤ p.2 + d ∧ p.2 ≤ p.1 + d

private lemma pair_mem (hm : 1 ≤ M) (m : ℕ) (hm' : m ∈ Ico M (2*M))
    (n : ℕ) (hn : n ∈ Icc 1 (X+H)) (v : ℕ) (hv : v ∈ Icc 1 (X+H))
    (hwn : productWeight X H g m n ≠ 0) (hwv : productWeight X H g m v ≠ 0) :
    (n,v) ∈ pairs ((X+H)/M) (2*H/M) := by
  have hn' := mem_Icc.mp (productWeight_support hwn)
  have hv' := mem_Icc.mp (productWeight_support hwv)
  have hm₀ := (mem_Ico.mp hm').1
  have h₀ : ∀ u r, m*u ≤ r → u ≤ r/M := by
    intro u r h
    rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm]
    exact (Nat.mul_le_mul_right u hm₀).trans h
  have hn₀ := h₀ n _ hn'.2
  have hv₀ := h₀ v _ hv'.2
  have hnv := h₀ (n-v) (2*H) (by rw [Nat.mul_sub]; omega)
  have hvn := h₀ (v-n) (2*H) (by rw [Nat.mul_sub]; omega)
  simp only [pairs, mem_filter, mem_product, mem_Icc] at hn hv ⊢
  omega

private lemma pairs_mass (hc : Majorant R c C) (L d : ℕ) :
    ∑ p ∈ pairs L d, divisorSum R c p.1 * divisorSum R c p.2 ≤
      (L*C+R) * ((↑(2*d+1):ℝ)*C+R) := by
  let w := divisorSum R c
  have hw := hc.nonneg
  have he : ∑ n ∈ Icc 1 L, w n ≤ L*C + R := by
    have hs : Icc 1 L = Ioc 0 (0+L) := by ext; simp only [mem_Icc,mem_Ioc]; omega
    rw [hs]
    exact hc.interval _ _
  have hC := (sum_nonneg (s := Ioc 0 (0+(2*d+1))) (fun i _ => hw i)).trans (hc.interval 0 (2*d+1))
  apply le_trans _ (mul_le_mul_of_nonneg_right he hC)
  rw [pairs,sum_filter,sum_product,sum_mul]
  refine sum_le_sum fun n hn => ?_
  have hfilter : ((Icc 1 (L+d)).filter fun j => n ≤ j+d ∧ j ≤ n+d) ⊆
      Ioc (n-1-d) (n-1-d + (2*d+1)) := by
    intro j hj
    simp only [mem_filter,mem_Icc,mem_Ioc] at hj ⊢
    omega
  simp only [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hfilter
    (fun _ _ _ => hw _)).trans (hc.interval _ _)) (hw _)

private lemma block_mass (hm : 1 ≤ M) (hRM : R ≤ M)
    (hRH : R*M ≤ H) (hMH : M ≤ H) (hHX : H ≤ X)
    (hC : 1 ≤ C) (hc : Majorant R c C) :
    (∑ m ∈ Ico M (2*M), divisorSum R c m)^2 *
      (∑ p ∈ pairs ((X+H)/M) (2*H/M), divisorSum R c p.1 * divisorSum R c p.2) ≤
      72 * C^4 * X * H := by
  have hcp := zero_lt_one.trans_le hC
  have h₁ : (↑((X+H)/M):ℝ)*M ≤ 2*X := by
    exact_mod_cast (Nat.div_mul_le_self (X+H) M).trans (by omega : X+H ≤ 2*X)
  have h₂ : (↑(2*(2*H/M)+1):ℝ)*M ≤ 5*H := by
    have he : (2*(2*H/M)+1)*M ≤ 5*H := by
      rw [Nat.add_mul, Nat.mul_assoc, one_mul]
      have := Nat.div_mul_le_self (2*H) M
      omega
    exact_mod_cast he
  have hrh : (R:ℝ)*M ≤ H := by exact_mod_cast hRH
  have hrm : (R:ℝ) ≤ M := by exact_mod_cast hRM
  have hhx : (H:ℝ) ≤ X := by exact_mod_cast hHX
  have hm₀ : ∑ m ∈ Ico M (2*M), divisorSum R c m ≤ 2*C*M := by
    have he : Ico M (2*M) = Ioc (M-1) (M-1+M) := by ext; simp only [mem_Ico,mem_Ioc]; omega
    rw [he]
    apply (hc.interval _ _).trans
    nlinarith only [hrm,mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) M)]
  have hu : ((↑((X+H)/M):ℝ)*C+R)*M ≤ 3*C*X := by
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hcp.le,hrh,hhx,
      mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) X)]
  have hv : ((↑(2*(2*H/M)+1):ℝ)*C+R)*M ≤ 6*C*H := by
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hcp.le,hrh,
      mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) H)]
  apply (mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun i _ => hc.nonneg i) hm₀ 2)
    (pairs_mass hc _ _) (sum_nonneg (fun _ _ => mul_nonneg (hc.nonneg _) (hc.nonneg _)))
    (sq_nonneg _)).trans
  apply le_trans _ (le_of_eq (show (2*C)^2 * ((3*C*X)*(6*C*H)) = 72*C^4*X*H by ring))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hu hv (by positivity) (by positivity)) (sq_nonneg (2*C)))

theorem wBlock_fourth (hm : 1 ≤ M) (hRM : R ≤ M)
    (hRH : R*M ≤ H) (hMH : M ≤ H) (hHX : H ≤ X)
    (hC : 1 ≤ C) (hc : Majorant R c C)
    (ha : ∀ m, |a m| ≤ divisorSum R c m) (hb : ∀ n, |b n| ≤ divisorSum R c n) :
    |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H),
       a m * b n * productWeight X H g m n| ^ 4 ≤
      72 * C^4 * X * H * wMoment X H M g (divisorSum R c) := by
  apply (wRectangular ha hb _ (pair_mem hm)).trans
  exact mul_le_mul_of_nonneg_right (block_mass hm hRM hRH hMH hHX hC hc) (fourth_nonneg _ _ _)

end Erdos470.Elementary
end
end

/- ## WeightedShifts -/
section
/-
# Positive shifts in the weighted fourth moment

The fourth moment is that of the original product weight multiplied
by the square root of the majorant at each factor. All geometric
restrictions remain valid.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Lattice

variable {M X H A B : ℕ} {K : ℝ} {g μ : ℕ → ℝ}

private lemma horizontal {m k n : ℕ} (hX : H < X) (hA : 4*M*H/(X-H) ≤ A)
    (hm : m < 2*M) (h₁ : wProduct X H g μ m n ≠ 0)
    (h₂ : wProduct X H g μ k n ≠ 0) : k-m ≤ A := by
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp (wProduct_support h₁)
  obtain ⟨hlo',hhi'⟩ := mem_Icc.mp (wProduct_support h₂)
  have hN : X-H ≤ 2*M*n := hlo.trans (Nat.mul_le_mul_right n hm.le)
  have hd : (k-m)*n ≤ 2*H := by rw [Nat.sub_mul]; omega
  apply le_trans _ hA
  rw [Nat.le_div_iff_mul_le (by omega)]
  calc
    _ ≤ (k-m)*(2*M*n) := Nat.mul_le_mul_left _ hN
    _ = 2*M*((k-m)*n) := by ring
    _ ≤ 2*M*(2*H) := Nat.mul_le_mul_left _ hd
    _ = _ := by ring

private lemma vertical {m n v : ℕ} (hM : 1 ≤ M) (hB : 2*H/M ≤ B)
    (hm : M ≤ m) (h₁ : wProduct X H g μ m n ≠ 0)
    (h₂ : wProduct X H g μ m v ≠ 0) : v-n ≤ B := by
  have hn := mem_Icc.mp (wProduct_support h₁)
  have hv := mem_Icc.mp (wProduct_support h₂)
  apply le_trans _ hB
  rw [Nat.le_div_iff_mul_le hM, Nat.mul_comm]
  apply (Nat.mul_le_mul_right _ hm).trans
  rw [Nat.mul_sub]
  omega

private lemma card_by_width {s : Finset ℕ} {B : ℕ}
    (hs : ∀ i ∈ s, ∀ j ∈ s, j-i ≤ B) : s.card ≤ B+1 := by
  by_cases h : s.Nonempty
  · let r := s.min' h
    have hc : s ⊆ Icc r (r+B) := by
      intro j hj
      have hr : r ≤ j := s.min'_le _ hj
      have hd : j-r ≤ B := hs _ (s.min'_mem h) _ hj
      exact mem_Icc.mpr ⟨hr, by omega⟩
    apply (card_le_card hc).trans
    rw [Nat.card_Icc]
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma sum_bound_by_width {s : Finset ℕ} {f : ℕ → ℝ}
    (hs : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → j-i ≤ B)
    (hK : 0 ≤ K) (hf : ∀ i ∈ s, f i ≤ K) :
    ∑ i ∈ s, f i ≤ ((B:ℝ)+1) * K := by
  classical
  have hc : (s.filter (fun i => f i ≠ 0)).card ≤ B+1 := by
    apply card_by_width
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact hs i hi j hj hi' hj'
  rw [← sum_filter_ne_zero s]
  apply (sum_le_card_nsmul _ _ K fun i hi => hf i (mem_filter.mp hi).1).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hK

private lemma line_energy {s : Finset ℕ} {f : ℕ → ℝ}
    (hs : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → j-i ≤ B)
    (hf : ∀ i, |f i| ≤ K) :
    ∑ i ∈ s, f i ^ 2 ≤ ((B:ℝ)+1) * K^2 := by
  apply sum_bound_by_width _ (sq_nonneg _)
  · intro i _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
  · intro i hi j hj hi' hj'
    exact hs i hi j hj (fun h => hi' (by simp [h])) (fun h => hj' (by simp [h]))

private lemma repeated_le {s t : Finset ℕ} {w : ℕ → ℕ → ℝ}
    (h : ∀ m ∈ s, ∑ n ∈ t, w m n ^ 2 ≤ ((B:ℝ)+1) * K^2) :
    repeated s t w ≤ ((B:ℝ)+1) * K^2 * (∑ m ∈ s, ∑ n ∈ t, w m n ^ 2) := by
  rw [repeated, mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h m hm) (sum_nonneg fun _ _ => sq_nonneg _)

private lemma diagonals_bound (hM : 1 ≤ M) (hX : H < X) (hA : 4*M*H/(X-H) ≤ A)
    (hB : 2*H/M ≤ B) (hg : ∀ m n, |wProduct X H g μ m n| ≤ K) :
    let w := wProduct X H g μ
    let s := Ico M (2*M)
    let t := Icc 1 (X+H)
    repeated s t w + repeated t s (fun n m => w m n) ≤
    M * ((B:ℝ)+1) * ((A:ℝ)+B+2) * K^4 := by
  intro w s t
  have hr : ∀ m ∈ s, ∑ n ∈ t, w m n ^ 2 ≤ ((B:ℝ)+1) * K^2 := by
    intro m hm
    exact line_energy (fun _ _ _ _ => vertical hM hB (mem_Ico.mp hm).1)
      (hg m)
  have hc : ∀ n ∈ t, ∑ m ∈ s, w m n ^ 2 ≤ ((A:ℝ)+1) * K^2 := by
    intro n _
    exact line_energy (fun _ hm _ _ => horizontal hX hA (mem_Ico.mp hm).2)
      (fun m => hg m n)
  have ht : (∑ m ∈ s, ∑ n ∈ t, w m n ^ 2) ≤ M * (((B:ℝ)+1) * K^2) := by
    have hs : s.card = M := by rw [show s = _ from rfl, Nat.card_Ico]; omega
    simpa only [nsmul_eq_mul, hs] using sum_le_card_nsmul s
      (fun m => ∑ n ∈ t, w m n ^ 2) _ hr
  apply (add_le_add (repeated_le hr)
    (repeated_le (w := fun n m => w m n) hc)).trans
  rw [sum_comm (s := t)]
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (show 0 ≤ ((B:ℝ)+1) * K^2 by positivity))
    (mul_le_mul_of_nonneg_left ht (show 0 ≤ ((A:ℝ)+1) * K^2 by positivity))).trans_eq ?_
  ring

/- ## Reindexing positive differences -/

private lemma index_by_difference (s : Finset ℕ) (m A : ℕ) (f : ℕ → ℝ)
    (h : ∀ k ∈ s, m < k → f k ≠ 0 → k-m ≤ A) :
    (∑ k ∈ s with m < k, f k) =
    ∑ a ∈ Icc 1 A with m+a ∈ s, f (m+a) := by
  apply sum_bij_ne_zero (fun k _ _ => k-m)
  · intro k hk hne
    obtain ⟨hk',hkm⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h k hk' hkm hne⟩,
      by rwa [Nat.add_sub_of_le hkm.le]⟩
  · intro k hk _ r hr _ he
    have hm₁ := (mem_filter.mp hk).2
    have hm₂ := (mem_filter.mp hr).2
    omega
  · intro a ha hne
    obtain ⟨ha',hs⟩ := mem_filter.mp ha
    have hlo := (mem_Icc.mp ha').1
    exact ⟨m+a,mem_filter.mpr ⟨hs,by omega⟩,hne,by omega⟩
  · intro k hk _
    rw [Nat.add_sub_of_le (mem_filter.mp hk).2.le]

private lemma box_support {w : ℕ → ℕ → ℝ} {m k n v : ℕ} (h : PrimeReduction.box w m k n v ≠ 0) :
    w m n ≠ 0 ∧ w k n ≠ 0 ∧ w m v ≠ 0 ∧ w k v ≠ 0 := by
  simp only [PrimeReduction.box, mul_ne_zero_iff] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

private lemma columns_shifted {m k n : ℕ} (hM : 1 ≤ M) (hB : 2*H/M ≤ B)
    (hm : M ≤ m) :
    let w := wProduct X H g μ
    (∑ v ∈ Icc 1 (X+H) with n < v, PrimeReduction.box w m k n v) =
    ∑ b ∈ Icc 1 B, PrimeReduction.box w m k n (n+b) := by
  intro w
  rw [index_by_difference _ n B]
  · apply sum_filter_of_ne
    intro b hb hne
    have hi := (mem_Icc.mp (wProduct_support (box_support hne).2.2.1)).2
    have hl := (mem_Icc.mp hb).1
    have hu := Nat.le_mul_of_pos_left (n+b) (hM.trans hm)
    exact mem_Icc.mpr ⟨by omega,hu.trans hi⟩
  · intro v _ _ hne
    exact vertical hM hB hm (box_support hne).1 (box_support hne).2.2.1

/-- The sum over the full shift box, including rows with m+a outside
the original dyadic block. -/
def wShifted (X H M A B : ℕ) (g μ : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H),
    PrimeReduction.box (wProduct X H g μ) m (m+a) n (n+b)

/-- With the upper row restriction still present the change of variables is exact. -/
theorem wIncreasing_eq_shifts (hM : 1 ≤ M) (hX : H < X)
    (hA : 4*M*H/(X-H) ≤ A) (hB : 2*H/M ≤ B) (g μ : ℕ → ℝ) :
    increasing (Ico M (2*M)) (Icc 1 (X+H)) (wProduct X H g μ) =
    ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ m ∈ Ico M (2*M) with m+a < 2*M,
      ∑ n ∈ Icc 1 (X+H), PrimeReduction.box (wProduct X H g μ) m (m+a) n (n+b) := by
  let s := Ico M (2*M)
  let t := Icc 1 (X+H)
  let w := wProduct X H g μ
  have hs (m : ℕ) (hm : m ∈ s) :
      (∑ k ∈ s with m < k, ∑ n ∈ t, ∑ v ∈ t with n < v, PrimeReduction.box w m k n v) =
      ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B,
        if m+a < 2*M then ∑ n ∈ t, PrimeReduction.box w m (m+a) n (n+b) else 0 := by
    rw [index_by_difference _ m A, sum_filter]
    · refine sum_congr rfl fun a _ => ?_
      rw [sum_ite_irrel]
      have hm' := mem_Ico.mp hm
      have hiff : m+a ∈ s ↔ m+a < 2*M := by rw [show s = _ from rfl, mem_Ico]; omega
      simp only [hiff]
      split
      · rw [sum_comm (s := Icc 1 B)]
        exact sum_congr rfl fun n _ => columns_shifted hM hB hm'.1
      · simp
    · intro k _ _ hne
      by_contra hlarge
      apply hne
      refine sum_eq_zero fun n _ => sum_eq_zero fun v _ => ?_
      by_contra hne'
      exact hlarge (horizontal hX hA (mem_Ico.mp hm).2
        (box_support hne').1 (box_support hne').2.1)
  rw [increasing, sum_congr rfl hs, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => (sum_filter _ _).symm

/- ## The cost of extending the upper row boundary -/

theorem wShifted_row_le {s : Finset ℕ} (hM : 1 ≤ M) (hB : 2*H/M ≤ B) (hK : 0 ≤ K)
    (hg : ∀ m n, |wProduct X H g μ m n| ≤ K) {m : ℕ} (hm : M ≤ m) (a b : ℕ) :
    |∑ n ∈ s, PrimeReduction.box (wProduct X H g μ) m (m+a) n (n+b)| ≤
    ((B:ℝ)+1) * K^4 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_bound_by_width _ (by positivity)
  · intro n _
    simp only [PrimeReduction.box, abs_mul]
    have h := hg
    rw [show K^4 = K*K*(K*K) by ring]
    exact mul_le_mul (mul_le_mul (h _ _) (h _ _) (abs_nonneg _) hK)
      (mul_le_mul (h _ _) (h _ _) (abs_nonneg _) hK) (by positivity) (by positivity)
  · intro n _ v _ hn hv
    exact vertical hM hB hm (box_support (abs_ne_zero.mp hn)).1
      (box_support (abs_ne_zero.mp hv)).1

private lemma extend_rows {R : ℝ} (hR : 0 ≤ R) {a : ℕ} (ha : a ≤ A)
    (f : ℕ → ℝ) (hf : ∀ m ∈ Ico M (2*M), |f m| ≤ R) :
    (∑ m ∈ Ico M (2*M) with m+a < 2*M, f m) ≤
    (∑ m ∈ Ico M (2*M), f m) + A * R := by
  let bad := (Ico M (2*M)).filter (fun m => ¬m+a < 2*M)
  have hcard : bad.card ≤ A := by
    have hs : bad ⊆ Ico (2*M-a) (2*M) := by
      intro m hm
      simp only [bad, mem_filter, mem_Ico] at hm ⊢
      omega
    apply (card_le_card hs).trans
    rw [Nat.card_Ico]
    omega
  have he : |∑ m ∈ bad, f m| ≤ A * R := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ R fun m hm => hf m (mem_filter.mp hm).1).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hR
  have hlow := (abs_le.mp he).1
  have hsplit := sum_filter_add_sum_filter_not (Ico M (2*M)) (fun m => m+a < 2*M) f
  unfold bad at hlow
  linarith

private lemma increasing_le (hM : 1 ≤ M) (hX : H < X)
    (hA : 4*M*H/(X-H) ≤ A) (hB : 2*H/M ≤ B) (hK : 0 ≤ K)
    (hg : ∀ m n, |wProduct X H g μ m n| ≤ K) :
    increasing (Ico M (2*M)) (Icc 1 (X+H)) (wProduct X H g μ) ≤
    wShifted X H M A B g μ + (A:ℝ)^2 * B * (B+1) * K^4 := by
  rw [wIncreasing_eq_shifts hM hX hA hB]
  have he : (A:ℝ)^2 * B * (B+1) * K^4 =
      ∑ _ ∈ Icc 1 A, ∑ _ ∈ Icc 1 B, A * (((B:ℝ)+1) * K^4) := by
    simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  rw [he, wShifted, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun b _ => extend_rows (by positivity) (mem_Icc.mp ha).2 _
    (fun m hm => wShifted_row_le hM hB hK hg (mem_Ico.mp hm).1 a b)

/-- The fourth moment reduces to base rows and columns with positive shifts
in a fixed rectangle. The loss accounts for repeats and the final rows. -/
theorem wMoment_le_shifts (hM : 1 ≤ M) (hX : H < X)
    (hA : 4*M*H/(X-H) ≤ A) (hB : 2*H/M ≤ B) (hK : 0 ≤ K)
    (hg : ∀ m n, |wProduct X H g μ m n| ≤ K) :
    wMoment X H M g μ ≤ 4 * wShifted X H M A B g μ + shiftError M A B K := by
  apply (fourth_le_diagonals _ _ _).trans
  apply (add_le_add (diagonals_bound hM hX hA hB hg)
    (mul_le_mul_of_nonneg_left (increasing_le hM hX hA hB hK hg)
      (show (0:ℝ) ≤ 4 by norm_num))).trans_eq
  rw [shiftError]
  ring

theorem wProduct_bound {R : ℕ} {c : ℕ → ℝ} {C F L : ℝ} (hc : Majorant R c C)
    (h : Window X H g F L) (m n : ℕ) :
    |wProduct X H g (divisorSum R c) m n| ≤ R*F := by
  have he (m : ℕ) : Real.sqrt (divisorSum R c m) ≤ Real.sqrt R :=
    Real.sqrt_le_sqrt (hc.upper m)
  rw [wProduct,abs_mul,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply mul_le_mul _ (productWeight_bound h.nonneg (fun i _ => h.size i) m n) (abs_nonneg _)
    (Nat.cast_nonneg R)
  exact (mul_le_mul (he m) (he n) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))

theorem wBox_eq (hw : ∀ i, 0 ≤ μ i) (X H : ℕ) (g : ℕ → ℝ) (m k n v : ℕ) :
    PrimeReduction.box (wProduct X H g μ) m k n v =
    (μ m * μ k) * (μ n * μ v) * PrimeReduction.box (productWeight X H g) m k n v := by
  calc
    _ = (Real.sqrt (μ m)^2 * Real.sqrt (μ k)^2) *
        (Real.sqrt (μ n)^2 * Real.sqrt (μ v)^2) * PrimeReduction.box (productWeight X H g) m k n v := by
          unfold PrimeReduction.box wProduct
          ring
    _ = _ := by simp only [Real.sq_sqrt (hw _)]

theorem subset_row_le {s : Finset ℕ} {L : ℝ} (h : Window X H g K L)
    (hM : 1 ≤ M) (hB : 2*H/M ≤ B) {m : ℕ} (hm : M ≤ m) (a b : ℕ) :
    |∑ n ∈ s, PrimeReduction.box (productWeight X H g) m (m+a) n (n+b)| ≤ ((B:ℝ)+1)*K^4 := by
  have he : wProduct X H g (fun _ => 1) = productWeight X H g := by
    funext
    simp [wProduct]
  rw [← he]
  exact wShifted_row_le hM hB h.nonneg (by
    rw [he]
    exact productWeight_bound h.nonneg (fun i _ => h.size i)) hm a b

end Erdos470.Elementary
end
end

/- ## KernelRows -/
section
/-
# Geometric sums for a weighted rectangle

Control the absolute row sums of the Gram matrix away from the
near-rational alternative. Taking differences removes both shift
weights from the geometric sum.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic PrimeReduction.Lattice

variable {A B : ℕ} {T θ : ℝ} {s : Finset ℕ}

def gram (B : ℕ) (x : ℝ) := ‖∑ n ∈ Icc 1 B, phase ((n:ℝ)*x)‖

theorem gram_nonneg (B : ℕ) (x : ℝ) : 0 ≤ gram B x := norm_nonneg _

theorem gram_le (B : ℕ) (x : ℝ) : gram B x ≤ B := by
  unfold gram
  exact (norm_sum_le _ _).trans_eq (by simp [Nat.card_Icc])

theorem gram_neg (B : ℕ) (x : ℝ) : gram B (-x) = gram B x := by
  simp only [gram, mul_neg, phase_neg, ← map_sum, Complex.norm_conj]

private lemma gram_sparse (hT : 0 < T) (hB : 0 < (B:ℝ))
    (hcard : (((Icc 1 A).filter fun (a : ℕ) => gap (a*θ) ≤ T/B).card:ℝ) ≤ A/T) :
    ∑ j ∈ Icc 1 A, gram B (j*θ) ≤ 2*A*B/T := by
  let P (j : ℕ) := gap (j*θ) ≤ T/B
  have hsmall (j : ℕ) (h : ¬P j) : gram B (j*θ) ≤ B/T := by
    have hh : T/B ≤ gap (j*θ) := le_of_not_ge h
    have he : Icc 1 B = Ico 1 (B+1) := by ext; simp only [mem_Icc,mem_Ico]; omega
    have hg : gram B (j*θ) * (2 * gap (j*θ)) ≤ 1 := by
      rw [gram,he]
      exact geom_interval _ _ _
    have hh' : T/B ≤ 2 * gap (j*θ) := by linarith [gap_nonneg (j*θ)]
    have hle := (mul_le_mul_of_nonneg_left hh' (gram_nonneg _ _)).trans hg
    field_simp at hle ⊢
    exact hle
  have hl : ∑ j ∈ Icc 1 A with P j, gram B (j*θ) ≤ A/T * B := by
    apply (sum_le_card_nsmul _ _ _ (fun (j : ℕ) _ => gram_le B (j*θ))).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hB.le
  have hr : ∑ j ∈ Icc 1 A with ¬P j, gram B (j*θ) ≤ A * (B/T) := by
    apply (sum_le_card_nsmul _ _ (B/T) fun j hj => hsmall j (mem_filter.mp hj).2).trans
    rw [nsmul_eq_mul]
    have h₀ : ((Icc 1 A).filter fun j => ¬P j).card ≤ A := by
      simpa [Nat.card_Icc] using card_filter_le (Icc 1 A) (fun j => ¬P j)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₀) (by positivity)
  rw [← sum_filter_add_sum_filter_not (Icc 1 A) P]
  exact (add_le_add hl hr).trans_eq (by ring)

private lemma diff_row (hs : s ⊆ Icc 1 A) {i : ℕ} (hi : i ∈ s) (B : ℕ) (θ : ℝ) :
    ∑ k ∈ s, gram B (((i:ℝ)-k)*θ) ≤
      2 * (B + ∑ j ∈ Icc 1 A, gram B (j*θ)) := by
  let G (j : ℕ) := gram B (j*θ)
  let t := insert 0 (Icc 1 A)
  have hG : ∑ j ∈ t, G j ≤ B + ∑ j ∈ Icc 1 A, gram B (j*θ) := by
    rw [show t = insert 0 (Icc 1 A) from rfl, sum_insert (by simp)]
    exact add_le_add (gram_le _ _) (le_refl _)
  have hi' := (mem_Icc.mp (hs hi)).2
  rw [← sum_filter_add_sum_filter_not s (fun k => k ≤ i), two_mul]
  apply add_le_add
  · apply le_trans _ hG
    apply le_trans _ (sum_injective_nat (f := G) (s := s.filter fun k => k ≤ i)
      (t := t) (fun k => i-k) ?_ ?_ (fun _ _ => gram_nonneg _ _))
    · refine sum_le_sum fun k hk => ?_
      simp only [G, Nat.cast_sub (mem_filter.mp hk).2, le_refl]
    · intro k hk
      rw [show t = insert 0 (Icc 1 A) from rfl,mem_insert,mem_Icc]
      omega
    · intro k hk l hl he
      simp only [mem_coe,mem_filter] at hk hl
      dsimp at he
      omega
  · apply le_trans _ hG
    apply le_trans _ (sum_injective_nat (f := G) (s := s.filter fun k => ¬k ≤ i)
      (t := t) (fun k => k-i) ?_ ?_ (fun _ _ => gram_nonneg _ _))
    · refine sum_le_sum fun k hk => ?_
      have hik : i ≤ k := (lt_of_not_ge (mem_filter.mp hk).2).le
      simp only [G, Nat.cast_sub hik, ← neg_sub (k:ℝ) (i:ℝ), neg_mul, gram_neg, le_refl]
    · intro k hk
      have := (mem_Icc.mp (hs (mem_filter.mp hk).1)).2
      rw [show t = insert 0 (Icc 1 A) from rfl,mem_insert,mem_Icc]
      omega
    · intro k hk l hl he
      simp only [mem_coe,mem_filter] at hk hl
      dsimp at he
      omega

theorem gram_alternative (hT : 1 ≤ T) (hA : 2*T ≤ A) (hB : 12*T^3 ≤ B)
    (hs : s ⊆ Icc 1 A) (θ : ℝ) :
    (∀ i ∈ s, ∑ k ∈ s, gram B (((i:ℝ)-k)*θ) ≤ 6*A*B/T) ∨
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 2*T ∧ ∃ p : ℤ, |(q:ℝ)*θ-p| ≤ 24*T^3/((A:ℝ)*B) := by
  let hits := (Icc 1 A).filter fun (i : ℕ) => gap (i*θ) ≤ T/B
  rcases le_or_gt (hits.card:ℝ) (A/T) with hsmall|hlarge
  · left
    intro i hi
    have ht := zero_lt_one.trans_le hT
    have hb : 0 < (B:ℝ) := lt_of_lt_of_le (by positivity) hB
    apply (diff_row hs hi B θ).trans
    have hg := gram_sparse ht hb hsmall
    have he : (B:ℝ) ≤ (A:ℝ)*B/T := by
      rw [le_div_iff₀ ht,mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hb.le
    linarith only [he,hg,show 6*(A:ℝ)*B/T = 3*(2*A*B/T) by ring,
      show 2*(A:ℝ)*B/T = 2*(A*B/T) by ring]
  · exact Or.inr (dense_hits hT hA hB (filter_subset _ _) hlarge
      (fun _ hi => (mem_filter.mp hi).2))

end Erdos470.Elementary
end
end

/- ## WeightedKernel -/
section
/-
# Bilinear exponential sums with two square-summable shift weights

The shift weights need no Fourier decay. A symmetric row-sum bound on
the Gram matrix suffices, so their mean squares are the only input.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic

variable {A B : ℕ} {P D θ : ℝ} {s : Finset ℕ} {α β : ℕ → ℝ}

def ShiftWeight (A : ℕ) (P : ℝ) (α : ℕ → ℝ) : Prop :=
  ∑ i ∈ Icc 1 A, (α i)^2 ≤ P*A

theorem ShiftWeight.squares (hw : ShiftWeight A P α) (hs : s ⊆ Icc 1 A) :
    ∑ i ∈ s, (α i)^2 ≤ P*A :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans hw

theorem ShiftWeight.local_sq (hw : ShiftWeight A P α) (hs : s ⊆ Icc 1 A) :
    (∑ i ∈ s, |α i|)^2 ≤ s.card*(P*A) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |α i|)
  simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hw.squares hs) (by positivity))

theorem ShiftWeight.total (hw : ShiftWeight A P α) (hp : 1 ≤ P) (hs : s ⊆ Icc 1 A) :
    ∑ i ∈ s, |α i| ≤ P*A := by
  have hp0 := zero_lt_one.trans_le hp
  have hc : (s.card:ℝ) ≤ P*A := by
    have hca : s.card ≤ A := by simpa [Nat.card_Icc] using card_le_card hs
    exact (Nat.cast_le.mpr hca).trans (le_mul_of_one_le_left (by positivity) hp)
  exact le_of_sq_le_sq ((hw.local_sq hs).trans ((mul_le_mul_of_nonneg_right hc
    (by positivity)).trans_eq (sq _).symm)) (by positivity)

def wKernel (α β : ℕ → ℝ) (s : Finset ℕ) (B : ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ s, ∑ b ∈ Icc 1 B, (α a:ℂ) * β b * phase ((b:ℝ)*(a*θ))

private def col (α : ℕ → ℝ) (s : Finset ℕ) (θ : ℝ) (b : ℕ) : ℂ :=
  ∑ a ∈ s, (α a:ℂ) * phase ((b:ℝ)*(a*θ))

private lemma kernel_cs (hw : ShiftWeight B P β) (α : ℕ → ℝ) (s : Finset ℕ) (θ : ℝ) :
    ‖wKernel α β s B θ‖^2 ≤ (P*B) * ∑ b ∈ Icc 1 B, ‖col α s θ b‖^2 := by
  have he : wKernel α β s B θ =
      ∑ b ∈ Icc 1 B, (β b:ℂ) * col α s θ b := by
    rw [wKernel, sum_comm]
    simp only [col, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  simp only [sq_abs]
  exact mul_le_mul_of_nonneg_right hw (sum_nonneg (fun _ _ => sq_nonneg _))

private lemma col_sq (α : ℕ → ℝ) (s : Finset ℕ) (B : ℕ) (θ : ℝ) :
    ∑ b ∈ Icc 1 B, ‖col α s θ b‖^2 ≤
      ∑ i ∈ s, ∑ k ∈ s, |α i| * |α k| * gram B (((i:ℝ)-k)*θ) := by
  have he : ((∑ b ∈ Icc 1 B, ‖col α s θ b‖^2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ k ∈ s, (α i:ℂ) * α k *
        ∑ b ∈ Icc 1 B, phase ((b:ℝ)*(((i:ℝ)-k)*θ)) := by
    rw [Complex.ofReal_sum]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, col, map_sum,
      sum_mul_sum, map_mul, Complex.conj_ofReal]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sub_mul, mul_sub, phase_sub]
    ring
  have hm := norm_sum_le (s := s) (fun i => ∑ k ∈ s, (α i:ℂ) * α k *
      ∑ b ∈ Icc 1 B, phase ((b:ℝ)*(((i:ℝ)-k)*θ)))
  rw [← he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at hm
  apply hm.trans
  refine sum_le_sum fun i _ => ?_
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,gram,le_refl]

private lemma schur {Z : ℝ} (hZ : 0 ≤ Z) (hs : s ⊆ Icc 1 A)
    (hw : ShiftWeight A P α)
    (hg : ∀ i ∈ s, ∑ k ∈ s, gram B (((i:ℝ)-k)*θ) ≤ Z) :
    ∑ i ∈ s, ∑ k ∈ s, |α i| * |α k| * gram B (((i:ℝ)-k)*θ) ≤ P*A*Z := by
  let G (i k : ℕ) := gram B (((i:ℝ)-k)*θ)
  have h1 : ∑ i ∈ s, ∑ k ∈ s, (α i)^2 * G i k ≤ P*A*Z := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (hw.squares hs) hZ)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hg i hi) (sq_nonneg _)
  have h2 : ∑ i ∈ s, ∑ k ∈ s, (α k)^2 * G i k ≤ P*A*Z := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h1
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    simp only [G,← neg_sub (i:ℝ) (k:ℝ),neg_mul,gram_neg]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [two_mul (P*A*Z)]
  refine le_trans ?_ (add_le_add h1 h2)
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
  rw [← add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (gram_nonneg _ _)
  nlinarith only [sq_nonneg (|α i|-|α k|),sq_abs (α i),sq_abs (α k)]

theorem wKernel_alternative (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hA : 2*D^2 ≤ A) (hB : 12*(D^2)^3 ≤ B)
    (ha : ShiftWeight A P α) (hb : ShiftWeight B P β)
    (hs : s ⊆ Icc 1 A) (θ : ℝ) :
    ‖wKernel α β s B θ‖ ≤ 3*P*A*B/D ∨
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 2*D^2 ∧
      ∃ p : ℤ, |(q:ℝ)*θ-p| ≤ 24*(D^2)^3/((A:ℝ)*B) := by
  rcases gram_alternative (one_le_pow₀ hD) hA hB hs θ with hg|hg
  · left
    have hp := zero_lt_one.trans_le hP
    have hd := zero_lt_one.trans_le hD
    apply le_of_sq_le_sq _ (by positivity)
    apply (kernel_cs hb α s θ).trans
    apply (mul_le_mul_of_nonneg_left ((col_sq α s B θ).trans
      (schur (by positivity) hs ha hg)) (show 0 ≤ P*B by positivity)).trans
    field_simp
    gcongr; norm_num
  · exact Or.inr hg

def rowSize (α β : ℕ → ℝ) (s : Finset ℕ) (B u : ℕ) : ℝ :=
  (u:ℝ)⁻¹ * ((∑ i ∈ s, |α i|)*(∑ j ∈ Icc 1 B, |β j|))

theorem rowSize_nonneg (α β : ℕ → ℝ) (s : Finset ℕ) (B u : ℕ) :
    0 ≤ rowSize α β s B u := by
  unfold rowSize
  positivity

theorem rectangle_norm {s : Finset ℕ} {u : ℕ} {z : ℕ → ℕ → ℂ} {E : ℝ}
    (α β : ℕ → ℝ) (B : ℕ) (hz : ∀ a b, ‖z a b‖ ≤ E) :
    ‖(u:ℂ)⁻¹ * ∑ a ∈ s, ∑ b ∈ Icc 1 B, (α a:ℂ) * β b * z a b‖ ≤
      rowSize α β s B u * E := by
  rw [norm_mul,norm_inv,Complex.norm_natCast,rowSize,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul_sum]
  simp only [sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hz i j) (by positivity)

theorem norm_wKernel_le (α β : ℕ → ℝ) (s : Finset ℕ) (B u : ℕ) (θ : ℝ) :
    ‖(u:ℂ)⁻¹ * wKernel α β s B θ‖ ≤ rowSize α β s B u := by
  simpa only [wKernel,mul_one] using rectangle_norm (s := s) (u := u)
    (z := fun a b => phase ((b:ℝ)*(a*θ))) α β B (E := 1) (fun _ _ => (norm_phase _).le)

end Erdos470.Elementary
end
end

/- ## WeightedSpectral -/
section
/-
# Spectral bound on weighted hyperbola rows

A large weighted kernel still lies on one of the finitely many strips
controlled by correlations against exact rational chirps.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {f : ZMod N → ℂ} {U K : Finset (ZMod N)}
    {F E D W : ℝ} {Q L P A B : ℕ} {X Ω ρ : ℝ} {α β : ℕ → ℝ}

private lemma line_distance {q : ℕ} {h k : ℤ} {r : ℝ} {u : ZMod N}
    (hX : 0 < X) (hu : 0 < u.val) (hq : 1 ≤ q)
    (hnear : |q * angle X u k - h| ≤ r) :
    |(k:ℝ) - slope X (q,h) * N * u.val| ≤ r * (N * (u.val:ℝ) / X) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := by linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hu' : 0 < (u.val:ℝ) := by exact_mod_cast hu
  have he : (k:ℝ) - slope X (q,h) * N * u.val =
      -((q * angle X u k - h) / q) * (N * (u.val:ℝ) / X) := by
    simp only [PrimeReduction.Cyclic.slope, angle]
    field_simp
    ring
  rw [he, abs_mul, abs_neg, abs_div, abs_of_pos hq₀, abs_of_pos
    (show 0 < N * (u.val:ℝ) / X by positivity)]
  exact mul_le_mul_of_nonneg_right
    ((div_le_self (abs_nonneg _) hq').trans hnear) (by positivity)

/-- The list of lines and offsets is common to every row. -/
theorem wKernel_cover {s : Finset ℕ} {u : ZMod N} {k : ℤ}
    (hX : 0 < X) (hu : 0 < u.val)
    (hD : 1 ≤ D)
    (hW : 1 ≤ W) (ha : ShiftWeight A W α) (hb : ShiftWeight B W β) (hA : 2*D^2 ≤ A) (hB : 12*(D^2)^3 ≤ B) (hs : s ⊆ Icc 1 A)
    (hQ : 2*D^2 ≤ Q) (hL : 2*D^2*Ω + radius A B (D^2) ≤ L)
    (hΩ : |angle X u k| ≤ Ω)
    (hP : radius A B (D^2) * (N * (u.val:ℝ) / X) + 1/2 ≤ P)
    (hlarge : 3*W*A*B/D < ‖wKernel α β s B (angle X u k)‖) :
    ∃ p ∈ fractions Q L, ∃ i ∈ offsets P, (k:ZMod N) = line (slope X p) i u := by
  obtain ⟨q,hq,hq',h,hh⟩ := (wKernel_alternative hW hD hA hB ha hb hs (angle X u k)).resolve_left
    hlarge.not_ge
  have hn : (q:ℝ) ≤ Q := hq'.trans hQ
  have hnum : |(h:ℝ)| ≤ L := by
    apply le_trans _ hL
    have hi := abs_sub_le (h:ℝ) ((q:ℝ)*angle X u k) 0
    rw [sub_zero, sub_zero, abs_sub_comm, abs_mul, abs_of_nonneg (show 0 ≤ (q:ℝ) by positivity)] at hi
    rw [add_comm] at hi
    have ht : 0 ≤ 2*D^2 := by positivity
    exact hi.trans (add_le_add (mul_le_mul hq' hΩ (abs_nonneg _) ht) hh)
  have hp : (q,h) ∈ fractions Q L := mem_product.mpr
    ⟨mem_Icc.mpr ⟨hq,Nat.cast_le.mp hn⟩,mem_offsets.mpr hnum⟩
  let z := slope X (q,h) * N * u.val
  have hz : |(k:ℝ) - z| ≤ radius A B (D^2) * (N * (u.val:ℝ) / X) :=
    line_distance hX hu hq hh
  refine ⟨(q,h),hp,k - round z,mem_offsets.mpr ?_,?_⟩
  · rw [Int.cast_sub]
    exact (abs_sub_le _ z _).trans ((add_le_add hz (abs_sub_round z)).trans hP)
  · unfold line
    change (k:ZMod N) = ((round z + (k-round z):ℤ):ZMod N)
    rw [add_sub_cancel]

/-- Complex weight after evaluating the shift sum at one Fourier frequency. -/
def wSpectralWeight (α β : ℕ → ℝ) (X : ℝ) (S : ZMod N → Finset ℕ) (B : ℕ)
    (κ : ZMod N → ℤ) (u k : ZMod N) :=
  (u.val:ℂ)⁻¹ * wKernel α β (S u) B (angle X u (κ k))

def wSpectralSum (α β : ℕ → ℝ) (X : ℝ) (f : ZMod N → ℂ) (U K : Finset (ZMod N))
    (S : ZMod N → Finset ℕ) (B : ℕ) (κ : ZMod N → ℤ) :=
  ∑ u ∈ U, ∑ k ∈ K, (mass f u k:ℂ) * wSpectralWeight α β X S B κ u k

/-- The retained rows and frequencies, with explicit strip multiplicity.
The integer lifts κ only matter on the retained frequencies. -/
theorem wSpectral_bound (hX : 0 < X) (hD : 1 ≤ D)
    (hW : 1 ≤ W) (ha : ShiftWeight A W α) (hb : ShiftWeight B W β) (hA : 2*D^2 ≤ A) (hB : 12*(D^2)^3 ≤ B)
    (hQ : 2*D^2 ≤ Q) (hL : 2*D^2*Ω + radius A B (D^2) ≤ L)
    (hwrap : NoWrap f U) (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F)
    (hpos : ∀ u ∈ U, 0 < u.val)
    (S : ZMod N → Finset ℕ) (hs : ∀ u ∈ U, S u ⊆ Icc 1 A)
    (hρ : 0 ≤ ρ) (hsize : ∀ u ∈ U, rowSize α β (S u) B u.val ≤ ρ)
    (κ : ZMod N → ℤ) (hκ : ∀ k ∈ K, (κ k : ZMod N) = k)
    (hΩ : ∀ u ∈ U, ∀ k ∈ K, |angle X u (κ k)| ≤ Ω)
    (hP : ∀ u ∈ U, radius A B (D^2) * (N * (u.val:ℝ) / X) + 1/2 ≤ P)
    (hp : ∀ p ∈ fractions Q L, ∀ k, ‖hat (chirp (slope X p) f) k‖ ≤ E) :
    ‖wSpectralSum α β X f U K S B κ‖ ≤
      (3*W*A*B/D) * (∑ u ∈ U, (u.val:ℝ)⁻¹) * F^4 +
      ρ * (((Q:ℝ)*(2*L+1)) * (2*P+1) * stripEnergy E f) := by
  let b (u : ZMod N) := (u.val:ℝ)⁻¹ * (3*W*A*B/D)
  have ht := zero_lt_one.trans_le hD
  have hw := zero_lt_one.trans_le hW
  have hcard : ((fractions Q L).card:ℝ) * (offsets P).card =
      ((Q:ℝ)*(2*L+1)) * (2*P+1) := by
    rw [fractions_card, offsets_card]
    push_cast
    rfl
  have hsumb : ∑ u ∈ U, b u = (3*W*A*B/D) * ∑ u ∈ U, (u.val:ℝ)⁻¹ := by
    unfold b
    rw [← sum_mul, mul_comm]
  rw [← hcard, ← hsumb]
  apply spectral_cover hwrap hF hf hp _ b (fun _ _ => by unfold b; positivity) (by positivity)
  · intro u hu k _
    exact (norm_wKernel_le α β (S u) B u.val _).trans (hsize u hu)
  · intro u hu k hk hlarge
    have hpu : 0 < (u.val:ℝ) := by exact_mod_cast hpos u hu
    rw [wSpectralWeight, norm_mul, norm_inv, Complex.norm_natCast] at hlarge
    have hh := wKernel_cover hX (hpos _ hu) hD hW ha hb hA hB (hs _ hu) hQ hL (hΩ _ hu _ hk)
      (hP _ hu) (lt_of_mul_lt_mul_left hlarge (inv_nonneg.mpr hpu.le))
    rwa [hκ _ hk] at hh

end Erdos470.Elementary
end
end

/- ## WeightedHyperbola -/
section
/-
# The hyperbolic family of four-point correlations

A Fourier estimate for integer shifts of the form floor(abX/u). The
support, first differences, band sizes, rational grid and losses are all
finite. The cancellation input is required only for a finite list of
quadratic phases.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {B : ℕ} {X F L R E ρ : ℝ}
    {f : ZMod N → ℂ} {U V : Finset (ZMod N)} {S : ZMod N → Finset ℕ}

variable {α β : ℕ → ℝ} {D W δ : ℝ}

/-- This uses cyclic means for the correlations and no normalization
of the sum over a,b. -/
def wHyperbola (α β : ℕ → ℝ) (X : ℝ) (f : ZMod N → ℂ) (V : Finset (ZMod N))
    (S : ZMod N → Finset ℕ) (B : ℕ) :=
  ∑ u ∈ V, (u.val:ℂ)⁻¹ * ∑ a ∈ S u, ∑ b ∈ Icc 1 B,
    (α a:ℂ) * β b * corr (pair f u) (pair f u) (vShift X a b u : ZMod N)

private def wFloorWeight (α β : ℕ → ℝ) (X : ℝ) (S : ZMod N → Finset ℕ) (B : ℕ)
    (u k : ZMod N) :=
  (u.val:ℂ)⁻¹ * ∑ a ∈ S u, ∑ b ∈ Icc 1 B,
    (α a:ℂ) * β b * phase (-(k.valMinAbs:ℝ) * (vShift X a b u:ℝ) / N)

private lemma char_floor (k : ZMod N) (v : ℕ) :
    ZMod.stdAddChar (-(k * (v:ZMod N))) = phase (-(k.valMinAbs:ℝ)*v/N) := by
  have he := stdAddChar_int N (-k.valMinAbs * v)
  push_cast at he
  rwa [neg_mul] at he

private lemma wHyperbola_eq (X : ℝ) (f : ZMod N → ℂ) (V : Finset (ZMod N))
    (S : ZMod N → Finset ℕ) (B : ℕ) :
    wHyperbola α β X f V S B =
    ∑ u ∈ V, ∑ k : ZMod N, (mass f u k:ℂ) * wFloorWeight α β X S B u k := by
  refine sum_congr rfl fun u _ => ?_
  simp only [autocorr_eq, char_floor, mass, wFloorWeight, mul_sum]
  simp_rw [sum_comm (t := (univ:Finset (ZMod N)))]
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

omit [NeZero N] in
private lemma floorWeight_le (X : ℝ) (u k : ZMod N) :
    ‖wFloorWeight α β X S B u k‖ ≤ rowSize α β (S u) B u.val := by
  rw [← mul_one (rowSize _ _ _ _ _)]
  exact rectangle_norm α β B (fun _ _ => (norm_phase _).le)

private lemma floor_phase_error (hX : 0 ≤ X) {k : ZMod N} (hk : k ∈ PrimeReduction.Cyclic.band N R)
    (a b : ℕ) (u : ZMod N) :
    ‖phase (-(k.valMinAbs:ℝ) * (vShift X a b u:ℝ) / N) -
      phase ((b:ℝ)*(a*angle X u k.valMinAbs))‖ ≤ 2*Real.pi*(R/N) := by
  let t := (a:ℝ)*b*X/u.val
  have ht : 0 ≤ t := by unfold t; positivity
  have hdist : |t-(vShift X a b u:ℝ)| ≤ 1 := by
    change |t-(⌊t⌋₊:ℝ)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
    linarith [Nat.lt_floor_add_one t]
  apply (phase_lipschitz _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : -(k.valMinAbs:ℝ) * (vShift X a b u:ℝ) / N -
      b * (a*angle X u k.valMinAbs) = k.valMinAbs * (t - (vShift X a b u:ℝ)) / N := by
    simp only [angle, t, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ (N:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_right (abs_nonneg _) hdist).trans (PrimeReduction.Cyclic.mem_band.mp hk)

private lemma weight_error (hX : 0 ≤ X) (hR : 0 < R) {u k : ZMod N}
    (hsize : rowSize α β (S u) B u.val ≤ ρ) (hk : k ∈ PrimeReduction.Cyclic.band N R) :
    ‖wFloorWeight α β X S B u k - wSpectralWeight α β X S B ZMod.valMinAbs u k‖ ≤
      ρ * (2*Real.pi*(R/N)) := by
  rw [wFloorWeight, wSpectralWeight, wKernel, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← mul_sub]
  exact (rectangle_norm α β B (fun a b => floor_phase_error hX hk a b u)).trans
    (mul_le_mul_of_nonneg_right hsize (by positivity))

private lemma weighted_mass {D Y : ℝ} {W : ZMod N → ℂ}
    {u : ZMod N} {K : Finset (ZMod N)} (hD : 0 ≤ D)
    (hw : ∀ k ∈ K, ‖W k‖ ≤ D) (hm : ∑ k ∈ K, mass f u k ≤ Y) :
    ‖∑ k ∈ K, (mass f u k:ℂ) * W k‖ ≤ D * Y := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hD)
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul, Complex.norm_of_nonneg (mass_nonneg _ _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hw _ hk) (mass_nonneg _ _ _)

/-- Error per retained row, containing a Fourier tail and a phase rounding. -/
def wRowLoss (N : ℕ) (ρ F L R : ℝ) :=
  ρ * ((2*F*L)/(4*R/N))^2 + ρ * (2*Real.pi*(R/N)) * F^4

private lemma row_error (hX : 0 ≤ X) (hR : 0 < R)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hρ : 0 ≤ ρ) {u : ZMod N}
    (hsize : rowSize α β (S u) B u.val ≤ ρ) :
    ‖(∑ k : ZMod N, (mass f u k:ℂ) * wFloorWeight α β X S B u k) -
      (∑ k ∈ PrimeReduction.Cyclic.band N R, (mass f u k:ℂ) * wSpectralWeight α β X S B ZMod.valMinAbs u k)‖ ≤
    wRowLoss N ρ F L R := by
  rw [← sum_sdiff (subset_univ (PrimeReduction.Cyclic.band N R)), add_sub_assoc, wRowLoss]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply weighted_mass (by positivity) (fun k _ => (floorWeight_le X u k).trans hsize)
    exact energy_outside_band hR (diff_pair_bound hF hf hd u)
  · simp only [← sum_sub_distrib, ← mul_sub]
    exact weighted_mass (by positivity) (fun k hk => weight_error hX hR hsize hk)
      (mass_le hF hf u _)

def wGridLoss (U : Finset (ZMod N)) (δ ρ F L R : ℝ) :=
  δ * F^4 + U.card * wRowLoss N ρ F L R

/-- Replace the integer hyperbola correlations by the sum over retained
frequencies, allowing an arbitrary cutoff on the shift rows. -/
theorem wHyperbola_error (hX : 0 ≤ X) (hR : 0 < R)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hUV : U ⊆ V)
    (hρ : 0 ≤ ρ) (hsize : ∀ u ∈ U, rowSize α β (S u) B u.val ≤ ρ)
    (hdiscard : ∑ u ∈ V \ U, rowSize α β (S u) B u.val ≤ δ) :
    ‖wHyperbola α β X f V S B - wSpectralSum α β X f U (PrimeReduction.Cyclic.band N R) S B ZMod.valMinAbs‖ ≤
    wGridLoss U δ ρ F L R := by
  rw [wHyperbola_eq, ← sum_sdiff hUV, add_sub_assoc, wGridLoss]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hdiscard (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun u hu => ?_
    exact weighted_mass (rowSize_nonneg _ _ _ _ _)
      (fun k _ => floorWeight_le X u k) (mass_le hF hf u _)
  · rw [wSpectralSum, ← sum_sub_distrib, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _
      fun u hu => row_error hX hR hF hf hd hρ (hsize u hu))

/- ## The finite hyperbola bound -/

def wHyperLoss (p : Parameters) (U : Finset (ZMod N)) (A B : ℕ) (D W δ ρ F L E : ℝ) :=
  wGridLoss U δ ρ F L p.freq +
    ((3*W*A*B/D) * (∑ u ∈ U, (u.val:ℝ)⁻¹) * F^4 +
      ρ * (((p.denom:ℝ)*(2*p.num+1)) * (2*p.offset+1) *
        (Real.exp (4*Real.pi) * (E^2 * (N * F^2)))))

private lemma slope_le {Q M : ℕ} {q : ℕ × ℤ} (hX : 0 < X) (hq : q ∈ fractions Q M) :
    |slope X q| ≤ M / X := by
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  have hn : (1:ℝ) ≤ q.1 := by exact_mod_cast (mem_Icc.mp hq₁).1
  rw [PrimeReduction.Cyclic.slope, abs_div, abs_neg, abs_of_pos (show 0 < q.1*X by positivity)]
  apply (div_le_div_of_nonneg_right (mem_offsets.mp hq₂) (by positivity : 0 ≤ q.1*X)).trans
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hX (le_mul_of_one_le_left hX.le hn)

private lemma strip_energy_le (hf : ∀ t, ‖f t‖ ≤ F) :
    stripEnergy E f ≤ Real.exp (4*Real.pi) * (E^2 * (N * F^2)) := by
  unfold stripEnergy
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [nsmul_eq_mul, card_univ, ZMod.card] using
    sum_le_card_nsmul univ (fun t => ‖f t‖^2) (F^2)
      (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hf t) 2)

/-- All frequency cancellations except a finite list of quadratic-phase
sums have been discharged. There is no primality assumption on f. -/
theorem wHyperbola_bound {p : Parameters} {A : ℕ}
    (hX : 0 < X) (had : Admissible p X A B U F L E)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hpad : ∀ t, f t ≠ 0 → t.val + 1 < N) (hwrap : NoWrap f U)
    (hUV : U ⊆ V) (hpos : ∀ u ∈ V, 0 < u.val)
    (hs : ∀ u ∈ U, S u ⊆ Icc 1 A)
    (hρ : 0 ≤ ρ) (hsize : ∀ u ∈ U, rowSize α β (S u) B u.val ≤ ρ)
    (hdiscard : ∑ u ∈ V \ U, rowSize α β (S u) B u.val ≤ δ)
    (hW : 1 ≤ W) (ha : ShiftWeight A W α) (hb : ShiftWeight B W β)
    (hD : 1 ≤ D) (he : p.T = D^2)
    (hp : CentralBound p X f E) :
    ‖wHyperbola α β X f V S B‖ ≤ wHyperLoss p U A B D W δ ρ F L E := by
  have hp' (q : ℕ × ℤ) (hq : q ∈ fractions p.denom p.num) :
      ∀ k, ‖hat (chirp (slope X q) f) k‖ ≤ E :=
    chirp_of_band (slope_le hX hq) hF hf hpad hd had.chirpFreq had.variation (hp q hq)
  have hΩ (u : ZMod N) (hu : u ∈ U) (k : ZMod N) (hk : k ∈ PrimeReduction.Cyclic.band N p.freq) :
      |angle X u k.valMinAbs| ≤ p.Ω := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hpu : 0 < (u.val:ℝ) := by exact_mod_cast hpos _ (hUV hu)
    rw [angle, abs_div, abs_mul, abs_neg, abs_of_pos hX,
      abs_of_pos (show 0 < N * (u.val:ℝ) by positivity), div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (PrimeReduction.Cyclic.mem_band.mp hk) hX.le).trans (had.angle _ hu)
  have hspec := wSpectral_bound hX hD hW ha hb (he ▸ had.sideA : 2*D^2 ≤ A)
    (by rw [← he]; exact had.sideB) (Q := p.denom) (L := p.num) (Ω := p.Ω) (P := p.offset)
    (by rw [← he]; exact had.denom) (by rw [← he]; exact had.num) hwrap
    hF hf (fun u hu => hpos u (hUV hu)) S hs hρ hsize
    ZMod.valMinAbs (fun k _ => ZMod.coe_valMinAbs k) hΩ (by rw [← he]; exact had.offset) hp'
  have herr := wHyperbola_error hX.le had.freq hF hf hd hUV hρ hsize hdiscard
  apply (norm_le_norm_sub_add _ _).trans
  rw [wHyperLoss]
  apply add_le_add herr
  apply hspec.trans
  apply add_le_add (le_refl _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (strip_energy_le hf)
    (by positivity)) (by positivity)

end Erdos470.Elementary
end
end

/- ## WeightedSlab -/
section
/-
# Transferring the weighted Fourier bound to integer slabs

Only the exact signed rational quadratic slopes and frequencies in
the stated band are used.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {X H M A B T : ℕ}
    {g α β : ℕ → ℝ} {F L E D W ρ δ : ℝ}

theorem RationalWaves.central {p : Parameters} (hw : RationalWaves X H T g)
    (h : Window X H g F L) (hN : 2*H < N)
    (hq : p.denom ≤ T) (hp : p.num ≤ T)
    (hf : p.chirpFreq/N ≤ T*(H:ℝ)/X) (he : (H:ℝ)/T ≤ N * E) :
    CentralBound p X (pad N X H g) E := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  intro r hr k hk
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hr
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hq₁
  have hnum : (-r.2).natAbs ≤ T := by
    rw [offsets,mem_Icc] at hq₂
    omega
  have hα : slope X r / 2 = ((-r.2:ℤ):ℝ)/(2*r.1*(X:ℝ)) := by
    rw [PrimeReduction.Cyclic.slope,Int.cast_neg,div_div]
    ring
  have hβ : |-(k.valMinAbs:ℝ)/N| ≤ T*(H:ℝ)/X := by
    rw [abs_div, abs_neg, abs_of_pos hn]
    exact (div_le_div_of_nonneg_right (PrimeReduction.Cyclic.mem_band.mp hk) hn.le).trans hf
  rw [h.hat_pad hN,hα,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left
    ((hw _ hlo (hhi.trans hq) _ hnum _ hβ).trans he) (inv_nonneg.mpr hn.le)).trans_eq
  exact inv_mul_cancel_left₀ hn.ne' _

def wSlabSum (X H M A B : ℕ) (g α β : ℕ → ℝ) :=
  ∑ u ∈ Icc 1 (2*H), (u:ℝ)⁻¹ * ∑ a ∈ slabRows X M A u, ∑ b ∈ Icc 1 B,
    α a * β b * plainCorr X H g u (a*b*X/u)

theorem wSlab_eq (h : Window X H g F L) (hN : 4*H + 2*M*B + 1 < N) (A : ℕ) :
    (wSlabSum X H M A B g α β:ℂ) =
      N * wHyperbola α β X (pad N X H g) (gridRows N H)
        (fun u => slabRows X M A u.val) B := by
  rw [wSlabSum, Complex.ofReal_sum, wHyperbola, mul_sum]
  apply sum_bij' (fun (u : ℕ) _ => (u:ZMod N)) (fun r _ => r.val)
  · intro u hu
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hu
    rw [mem_gridRows, ZMod.val_natCast_of_lt (by omega)]
    exact ⟨hlo,hhi⟩
  · exact fun r hr => mem_Icc.mpr (mem_gridRows.mp hr)
  · intro u hu
    exact ZMod.val_natCast_of_lt (by have := mem_Icc.mp hu; omega)
  · exact fun r _ => ZMod.natCast_zmod_val r
  · intro u hu
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hu
    have he : (u:ZMod N).val = u := ZMod.val_natCast_of_lt (by omega)
    simp only [he, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, vShift_int]
    rw [mul_left_comm]
    congr 1
    simp only [mul_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hv := slab_shift_le hlo ha hb
    rw [h.corr_pad (N := N) (by omega)]
    ring

/-- An explicit ordinary-integer bound in terms of the quadratic-wave input. -/
theorem wSlab_bound (h : Window X H g F L) (hN : 4*H + 2*M*B + 1 < N)
    {p : Parameters} {U : Finset (ZMod N)}
    (hU : U ⊆ gridRows N H) (had : Admissible p X A B U F L E)
    (hρ : 0 ≤ ρ)
    (hsize : ∀ u ∈ U, rowSize α β (slabRows X M A u.val) B u.val ≤ ρ)
    (hdiscard : ∑ u ∈ gridRows N H \ U,
      rowSize α β (slabRows X M A u.val) B u.val ≤ δ)
    (hW : 1 ≤ W) (ha : ShiftWeight A W α) (hb : ShiftWeight B W β)
    (hD : 1 ≤ D) (he : p.T = D^2)
    (hp : CentralBound p X (pad N X H g) E) :
    |wSlabSum X H M A B g α β| ≤ N * wHyperLoss p U A B D W δ ρ F L E := by
  have hx : 0 < X := by have := h.sep; omega
  have hn : 2*H+1 < N := by omega
  have hwrap : NoWrap (pad N X H g) U := by
    intro u hu t ht
    have := h.pad_support t ht
    have := mem_gridRows.mp (hU hu)
    omega
  rw [← Real.norm_eq_abs, ← Complex.norm_real, wSlab_eq h hN A, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  exact wHyperbola_bound (by exact_mod_cast hx) had h.nonneg h.pad_size (h.pad_diff hn)
    (fun t ht => by have := h.pad_support t ht; omega) hwrap hU
    (fun _ hu => (mem_gridRows.mp hu).1) (fun _ _ => filter_subset _ _)
    hρ hsize hdiscard hW ha hb hD he hp

theorem wSlab_reindex (h : Window X H g F L) (hM : 1 ≤ M) (A B : ℕ) :
    wSlabSum X H M A B g α β =
    ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, α a * β b * ∑ m ∈ Ico M (2*M), ∑ u ∈ slab (a*X) m,
      (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u) := by
  rw [wSlabSum]
  conv_lhs => simp only [slabRows, sum_filter, mul_ite, mul_zero, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have he (b : ℕ) : (∑ m ∈ Ico M (2*M), ∑ u ∈ slab (a*X) m,
      (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u)) =
      ∑ u ∈ Icc 1 (2*H) with M*u ≤ a*X ∧ a*X < 2*M*u,
      (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u) := by
    exact sum_slabs hM _ _ _ (fun _ hu => by rw [h.corr_large hu, mul_zero])
  simp_rw [he, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := Icc 1 B)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_ite_irrel]
  simp [mul_left_comm]

end Erdos470.Elementary
end
end

/- ## WeightedSlabLoss -/
section
/-
# Error of the integer slab approximation with shift weights

Here a pointwise upper bound is affordable, since all endpoint and
rounding errors have power savings.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice

variable {X H M A B m a b u : ℕ} {F L Q : ℝ} {g α β : ℕ → ℝ}

def wMeanBlock (X H M A B : ℕ) (g α β : ℕ → ℝ) :=
  ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, α a * β b *
    ∑ m ∈ Ico M (2*M), meanRow X H g a b m

private lemma slab_first_move (hM : 1 ≤ M) (hm : M ≤ m)
    (ha : a ≤ A) (hu : u ∈ slab (a*X) m) :
    |(↑(a*X/m):ℝ)-u| ≤ A*(X:ℝ)/(M:ℝ)^2 := by
  have hm₀ := hM.trans hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm₀
  have hm₁ : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hhi := (mem_Ioc.mp hu).2
  have hlo := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp (mem_Ioc.mp hu).1
  have hu' : (a:ℝ)*X/(m+1) ≤ u := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)]
    exact_mod_cast hlo.le
  have hdiv : (↑(a*X/m):ℝ) ≤ a*(X:ℝ)/m := by
    rw [← Nat.cast_mul]
    exact Nat.cast_div_le
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hhi))]
  apply (sub_le_sub hdiv hu').trans
  rw [show (a:ℝ)*X/m - a*X/(m+1) = a*X/(m*(m+1)) by field_simp; ring, sq]
  gcongr
  linarith

private lemma slab_second_move (hb : b ≤ B) (hM : 0 < m)
    (hu : u ∈ slab (a*X) m) :
    |(↑(b*m):ℝ) - ↑(a*b*X/u)| ≤ B := by
  have hu₀ := slab_pos hu
  have he := (mem_slab hM hu₀).mp hu
  have hlo : b*m ≤ a*b*X/u := by
    rw [Nat.le_div_iff_mul_le hu₀, Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left b (show m*u ≤ a*X by
      rw [← he]; exact Nat.div_mul_le_self _ _))
    exact le_of_eq (by ring)
  have hhi : a*b*X/u ≤ b*(m+1) := by
    have hl := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp (mem_Ioc.mp hu).1
    apply Nat.le_of_mul_le_mul_right _ hu₀
    calc
      _ ≤ a*b*X := Nat.div_mul_le_self _ _
      _ = b*(a*X) := by ring
      _ ≤ b*(u*(m+1)) := Nat.mul_le_mul_left _ hl.le
      _ = _ := by ring
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlo)),
    ← Nat.cast_sub hlo, Nat.cast_le]
  rw [Nat.mul_add, Nat.mul_one] at hhi
  omega

private def slabRow (X H : ℕ) (g : ℕ → ℝ) (a b m : ℕ) :=
  ∑ u ∈ slab (a*X) m, (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u)

private lemma weighted_error {s : Finset ℕ} {G : ℕ → ℝ} {x y D C W : ℝ}
    (h₁ : |(m:ℝ)⁻¹ - ∑ u ∈ s, (u:ℝ)⁻¹| ≤ x)
    (h₂ : (∑ u ∈ s, (u:ℝ)⁻¹) ≤ y)
    (hC : |C| ≤ D) (hW : 0 ≤ W) (hG : ∀ u ∈ s, |C-G u| ≤ W) :
    |(m:ℝ)⁻¹*C - ∑ u ∈ s, (u:ℝ)⁻¹ * G u| ≤ x * D + y * W := by
  have h := (abs_nonneg _).trans h₁
  apply (abs_sub_le _ ((∑ u ∈ s, (u:ℝ)⁻¹)*C) _).trans
  apply add_le_add
  · rw [← sub_mul, abs_mul]
    exact mul_le_mul h₁ hC (abs_nonneg _) h
  · rw [sum_mul, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right h₂ hW)
    rw [sum_mul]
    refine sum_le_sum fun u hu => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hG u hu) (by positivity)

private lemma slab_pair_loss (h : Window X H g F L) (hM : 1 ≤ M)
    (hs : M^2 ≤ 2*X) (ha : a ∈ Icc 1 A) (hb : b ∈ Icc 1 B) :
    |∑ m ∈ Ico M (2*M), (meanRow X H g a b m - slabRow X H g a b m)| ≤
    (2*(H:ℝ)+1) * (6 * variation F L * (A*(X:ℝ)/(M:ℝ)^2+B) + F^4/M) +
    ((2*(H:ℝ)+1) * F^4 * (2*(M:ℝ)^2/X)) * (a:ℝ)⁻¹ := by
  have hmp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hxp : 0 < (X:ℝ) := by exact_mod_cast h.Xpos
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
  have hp : 0 < a*X := Nat.mul_pos ha₁ h.Xpos
  have hs' := hs.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left X ha₁))
  have hv := h.var_nonneg
  let W := (2*(H:ℝ)+1) * (variation F L * (A*(X:ℝ)/(M:ℝ)^2+B))
  have hw : 0 ≤ W := by unfold W; positivity
  have he (m : ℕ) (hm : m ∈ Ico M (2*M)) :
      |meanRow X H g a b m - slabRow X H g a b m| ≤
      (1/(M:ℝ)^2 + 2*M/((a*X:ℕ):ℝ)) * ((2*(H:ℝ)+1)*F^4) + 6/M * W := by
    apply weighted_error (slab_mass_error hM hm hp) (slab_mass_le hM hm hp hs')
      (h.corr_bound _ _) hw
    intro u hu
    exact h.corr_move (add_le_add (slab_first_move hM (mem_Ico.mp hm).1 ha₂ hu)
      (slab_second_move (mem_Icc.mp hb).2 (hM.trans (mem_Ico.mp hm).1) hu))
  apply (abs_sum_card he).trans_eq
  rw [Nat.card_Ico, show 2*M-M=M by omega, Nat.cast_mul]
  unfold W
  have hap : 0 < (a:ℝ) := by exact_mod_cast ha₁
  field_simp
  ring

theorem wMean_sub_slab (h : Window X H g F L) (hM : 1 ≤ M)
    (hs : M^2 ≤ 2*X) (hA : A ≤ X) (B : ℕ)
    (ha : ∀ a, |α a| ≤ Q) (hb : ∀ b, |β b| ≤ Q) :
    |wMeanBlock X H M A B g α β - wSlabSum X H M A B g α β| ≤
      Q^2 * slabLoss X H M A B F L := by
  let C := (2*(H:ℝ)+1) * (6 * variation F L * (A*(X:ℝ)/(M:ℝ)^2+B) + F^4/M)
  let D := (2*(H:ℝ)+1) * F^4 * (2*(M:ℝ)^2/X)
  have hD : 0 ≤ D := by unfold D; positivity
  have hslab : wSlabSum X H M A B g α β =
      ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, α a * β b *
        ∑ m ∈ Ico M (2*M), slabRow X H g a b m :=
    wSlab_reindex h hM A B
  rw [wMeanBlock,hslab]
  simp only [← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : ∑ a ∈ Icc 1 A, ∑ _b ∈ Icc 1 B, (C + D * (a:ℝ)⁻¹) ≤
      slabLoss X H M A B F L := by
    calc
    _ = (A:ℝ)*B*C + B*D * ∑ a ∈ Icc 1 A, (a:ℝ)⁻¹ := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
        mul_add, sum_add_distrib, ← mul_sum]
      ring
    _ ≤ (A:ℝ)*B*C + B*D * logScale X :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (sum_reciprocals (by omega))
        (by positivity))
    _ = _ := by unfold C D slabLoss; ring
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  conv_rhs => simp only [mul_sum]
  refine sum_le_sum fun a ha' => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun b hb' => ?_
  rw [abs_mul,abs_mul]
  have hQ : 0 ≤ Q := (abs_nonneg _).trans (ha a)
  have hQ' : |α a| * |β b| ≤ Q^2 := by
    rw [sq]
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) hQ
  exact mul_le_mul hQ' (slab_pair_loss h hM hs ha' hb') (abs_nonneg _) (sq_nonneg _)

end Erdos470.Elementary
end
end

/- ## ShiftAveraging -/
section
/-
# Reduction to the unweighted lattice in two residue classes

The four arithmetic weights expand into two independent divisor pairs.
The constant terms give the two shift densities exactly. The coefficient
mass appears only on the error term.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Lattice

variable {X H M A B R : ℕ} {D C : ℝ} {g c : ℕ → ℝ}

def resBox (s t : Finset ℕ) (f : ℕ → ℕ → ℝ) (u v i j : ℕ) :=
  resSum s u i (fun m => resSum t v j (f m))

private lemma box_expand (s t : Finset ℕ) (f : ℕ → ℕ → ℝ) (a b R : ℕ) (c : ℕ → ℝ) :
    (∑ m ∈ s, ∑ n ∈ t,
      (divisorSum R c m * divisorSum R c (m+a)) *
      (divisorSum R c n * divisorSum R c (n+b)) * f m n) =
    ∑ p ∈ compatible R a, ∑ q ∈ compatible R b, pairCoeff c p * pairCoeff c q *
      resBox s t f (shiftPeriod p) (shiftPeriod q) (crtResidue p a) (crtResidue q b) := by
  simp_rw [pair_expand,sum_mul_sum]
  simp only [sum_mul]
  simp_rw [sum_comm (s := t) (t := compatible R a)]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [sum_comm (s := t) (t := compatible R b)]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp only [resBox,resSum,sum_filter,mul_ite,ite_mul,zero_mul,mul_zero,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split <;> simp_all

theorem double_transfer (hc : Majorant R c C) (a b : ℕ)
    (s t : Finset ℕ) (f : ℕ → ℕ → ℝ) (Y : ℝ) (hD : 0 ≤ D)
    (h : ∀ u v i j, 1 ≤ u → u ≤ R^2 → 1 ≤ v → v ≤ R^2 →
      |resBox s t f u v i j - ((u:ℝ)*v)⁻¹ * Y| ≤ D) :
    |(∑ m ∈ s, ∑ n ∈ t,
      (divisorSum R c m * divisorSum R c (m+a)) *
      (divisorSum R c n * divisorSum R c (n+b)) * f m n) -
      shiftDensity R c a * shiftDensity R c b * Y| ≤ (R:ℝ)^4 * D := by
  rw [box_expand, shiftDensity_compatible, shiftDensity_compatible, sum_mul_sum]
  simp only [sum_mul,← sum_sub_distrib]
  have he := mul_le_mul (hc.compatible_mass a) (hc.compatible_mass b)
    (sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)
  rw [show (R:ℝ)^4=(R:ℝ)^2*R^2 by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right he hD)
  rw [sum_mul_sum]
  simp only [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p hp => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hu,hu'⟩ := shiftPeriod_bounds (mem_filter.mp hp).1
  obtain ⟨hv,hv'⟩ := shiftPeriod_bounds (mem_filter.mp hq).1
  have bound := h _ _ (crtResidue p a) (crtResidue q b) hu hu' hv hv'
  rw [← abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (abs_nonneg _))
  rw [← abs_mul]
  exact le_of_eq (congrArg abs (by simp only [div_eq_mul_inv,mul_inv_rev]; ring))

def restrictedRow (X H : ℕ) (g : ℕ → ℝ) (a b v j m : ℕ) :=
  resSum (Icc 1 (X+H)) v j (fun n => PrimeReduction.box (productWeight X H g) m (m+a) n (n+b))

def RowApprox (X H M A B R : ℕ) (g : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ a b, a ≤ A → b ≤ B → ∀ u v i j, 1 ≤ u → u ≤ R^2 → 1 ≤ v → v ≤ R^2 →
    |resSum (Ico M (2*M)) u i (restrictedRow X H g a b v j) -
       ((u:ℝ)*v)⁻¹ * (∑ m ∈ Ico M (2*M), meanRow X H g a b m)| ≤ D

theorem shift_to_mean (hc : Majorant R c C) (hD : 0 ≤ D)
    (h : RowApprox X H M A B R g D) :
    |wShifted X H M A B g (divisorSum R c) -
      wMeanBlock X H M A B g (shiftDensity R c) (shiftDensity R c)| ≤
        A * (B:ℝ) * (R:ℝ)^4 * D := by
  rw [wShifted,wMeanBlock]
  simp only [wBox_eq hc.nonneg, ← sum_sub_distrib]
  have he : (A:ℝ)*B*(R:ℝ)^4*D = ∑ _a ∈ Icc 1 A, ∑ _b ∈ Icc 1 B, (R:ℝ)^4*D := by
    simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a ha => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun b hb => ?_
  exact double_transfer hc a b _ _ (fun m n => PrimeReduction.box (productWeight X H g) m (m+a) n (n+b))
    _ hD (h a b (mem_Icc.mp ha).2 (mem_Icc.mp hb).2)

end Erdos470.Elementary
end
end

/- ## ResidueRows -/
section
/-
# Periodizing a row in a prescribed column residue

Sampling only columns n congruent to j modulo v changes the period
from m to mv. The translate in the residue variable does not affect
the average or the step bound.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {X H M A B ℓ m n t a b u v i j : ℕ} {g : ℕ → ℝ} {F L : ℝ}

def restrictedFrozen (X H : ℕ) (g : ℕ → ℝ) (a b v j m t : ℕ) :=
  resSum (Icc 1 (X+H)) v j (fun n => four g (m*n+t*(X/m)) (a*(X/m)) (b*m))

private lemma support_card {s : Finset ℕ} {y : ℕ → ℕ} (hX : H < X) (hM : 1 ≤ M)
    (hB : 2*H/M ≤ B) (hy : ∀ i ∈ s, y i ∈ Icc (X-H) (X+H))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → y i + M ≤ y j) : s.card ≤ B+1 := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hc := separated_count (s := s) (f := fun i => (y i:ℝ)) hM'
    (by exact_mod_cast (by omega : X-H ≤ X+H) : (↑(X-H):ℝ) ≤ ↑(X+H:ℕ))
    (fun i hi => ⟨Nat.cast_le.mpr (mem_Icc.mp (hy i hi)).1,
      Nat.cast_le.mpr (mem_Icc.mp (hy i hi)).2⟩)
    (fun i hi j hj hij => by exact_mod_cast hsep i hi j hj hij)
  rw [Nat.cast_add, Nat.cast_sub hX.le, show (X:ℝ)+H-(X-H) = 2*H by ring] at hc
  have hb := (div_lt_iff₀ hM').mpr (span_lt hM hB)
  have : (s.card:ℝ) < (B:ℝ)+2 := by linarith
  have : s.card < B+2 := by exact_mod_cast this
  omega

private lemma affine_count (hX : H < X) (hM : 1 ≤ M) (hB : 2*H/M ≤ B)
    (hm : M ≤ m) (c : ℕ) {s : Finset ℕ} :
    (s.filter fun n => m*n+c ∈ Icc (X-H) (X+H)).card ≤ B+1 := by
  apply support_card (y := fun n => m*n+c) hX hM hB (fun _ hi => (mem_filter.mp hi).2)
  intro i _ j _ hij
  have h := Nat.mul_le_mul_left m (show i+1 ≤ j by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem restricted_freeze (h : Window X H g F L) (hM : 1 ≤ M) (hm : M ≤ m)
    (hB : 2*H/M ≤ B) (ht : t < ℓ) (ha : a ≤ A) (hb : b ≤ B) :
    |restrictedRow X H g a b v j (m+t) - restrictedFrozen X H g a b v j m t| ≤
      2*((B:ℝ)+1)*variation F L * drift X M A B ℓ := by
  let I := Icc (X-H) (X+H)
  let J := (Icc 1 (X+H)).filter (fun n => n ≡ j [MOD v])
  let S := J.filter fun n => (m+t)*n+0 ∈ I
  let T := J.filter fun n => m*n+t*(X/m) ∈ I
  let w := productWeight X H g
  let z (n : ℕ) := PrimeReduction.box w (m+t) (m+t+a) n (n+b) -
      four g (m*n+t*(X/m)) (a*(X/m)) (b*m)
  have he : restrictedRow X H g a b v j (m+t) - restrictedFrozen X H g a b v j m t =
      ∑ n ∈ S ∪ T, z n := by
    rw [restrictedRow, restrictedFrozen, resSum, resSum, ← sum_sub_distrib]
    symm
    apply sum_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    intro n hn hout
    have hs : (m+t)*n ∉ I := fun h₁ =>
      hout (mem_union_left _ (mem_filter.mpr ⟨hn,h₁⟩))
    have ht' : m*n+t*(X/m) ∉ I := fun h₁ =>
      hout (mem_union_right _ (mem_filter.mpr ⟨hn,h₁⟩))
    simp only [z,w,PrimeReduction.box, h.product_eq, four, h.zero_of_out hs, h.zero_of_out ht',
      zero_mul, sub_self]
  have hc : (S ∪ T).card ≤ 2*(B+1) := by
    have hs : S.card ≤ B+1 := affine_count h.sep hM hB (le_trans hm (Nat.le_add_right _ _)) _
    have ht' : T.card ≤ B+1 := affine_count h.sep hM hB hm _
    exact (card_union_le _ _).trans (by omega)
  have hz (n : ℕ) (hn : n ∈ S ∪ T) : |z n| ≤ variation F L * drift X M A B ℓ := by
    apply h.freeze_move hM hm hB ht ha hb
    rcases mem_union.mp hn with hi | hi
    · exact Or.inl (mem_filter.mp hi).2
    · exact Or.inr (mem_filter.mp hi).2
  rw [he, mul_assoc _ (variation F L)]
  apply (abs_sum_card hz).trans
  have := h.var_nonneg
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold drift; positivity)

private lemma restricted_affine (h : Window X H g F L) (hm : 0 < m)
    {c : ℕ} (hc : c < X-H) (r s : ℕ) :
    resSum (Icc 1 (X+H)) v j (fun n => four g (m*n+c) r s) =
      residue X H g r s ((m*j+c:ℕ):ZMod (m*v)) := by
  rw [resSum,residue]
  apply sum_bij_ne_zero (fun n _ _ => m*n+c)
  · intro n hn hne
    have hg : g (m*n+c) ≠ 0 := fun hzero => hne (by simp [four,hzero])
    exact mem_filter.mpr ⟨h.support _ hg,(ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (((mem_filter.mp hn).2.mul_left' m).add_right c)⟩
  · intro i _ _ j _ _ he
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel he)
  · intro x hx hne
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hx'
    have hxj := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    have hd : m ∣ x-c := by
      have h₁ : m*j+c ≡ c [MOD m] := by
        rw [Nat.add_comm]
        exact Nat.add_mul_mod_self_left _ _ _
      exact (Nat.modEq_iff_dvd' (by omega : c ≤ x)).mp ((hxj.of_mul_right v).trans h₁).symm
    have he' : m*((x-c)/m)+c = x := by rw [Nat.mul_div_cancel' hd]; omega
    have hj : (x-c)/m ≤ X+H := (Nat.div_le_self _ _).trans (by omega)
    have hj' : 1 ≤ (x-c)/m :=
      Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-c) hd) hm
    have hr : (x-c)/m ≡ j [MOD v] := by
      apply Nat.ModEq.mul_left_cancel' hm.ne'
      apply Nat.ModEq.add_right_cancel' c
      rwa [he']
    exact ⟨(x-c)/m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj',hj⟩,hr⟩,by rwa [he'],he'⟩
  · intros; rfl

def resPeriodic (X H : ℕ) (g : ℕ → ℝ) (a b m v i j : ℕ) (r : ZMod (m*v)) : ℂ :=
  (residue X H g (a*(X/m)) (b*m) (r + ((m*j + i*(X/m):ℕ):ZMod (m*v))) : ℂ)

theorem resPeriodic_row (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hm : M ≤ m) (hw : 2*ℓ ≤ M) (ht : i+u*t < ℓ) (a b v j : ℕ) :
    (restrictedFrozen X H g a b v j m (i+u*t) : ℂ) =
      resPeriodic X H g a b m v i j ((t:ZMod (m*v)) * ((u*(X/m):ℕ):ZMod (m*v))) := by
  rw [restrictedFrozen,restricted_affine h (hM.trans hm) (start_below hX h.sep hm hw ht),
    resPeriodic]
  rw [← Nat.cast_mul,← Nat.cast_add,show t*(u*(X/m))+(m*j+i*(X/m)) =
    m*j+(i+u*t)*(X/m) by ring]

theorem resPeriodic_mean [NeZero (m*v)] (X H : ℕ) (g : ℕ → ℝ) (a b i j : ℕ) :
    hat (resPeriodic X H g a b m v i j) 0 =
      (((v:ℝ)⁻¹ * cellMean X H g a b m:ℝ):ℂ) := by
  rw [hat,ZMod.dft_apply_zero,cellMean,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_natCast,← residue_total (m := m*v),
    Complex.ofReal_sum]
  unfold resPeriodic
  rw [Nat.cast_mul,mul_inv_rev,mul_assoc]
  congr 2
  exact Fintype.sum_equiv (Equiv.addRight ((m*j+i*(X/m):ℕ):ZMod (m*v))) _ _ (fun _ => rfl)

theorem resPeriodic_diff (h : Window X H g F L) (hM : 1 ≤ M)
    (hm : M ≤ m) (hv : 1 ≤ v) (hB : 2*H/M ≤ B) (a b i j : ℕ) (r : ZMod (m*v)) :
    ‖diff (resPeriodic X H g a b m v i j) r‖ ≤ 2*((B:ℝ)+1) * variation F L := by
  rw [diff,resPeriodic,resPeriodic,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    add_right_comm r 1]
  exact h.residue_step hM (hm.trans (Nat.le_mul_of_pos_right _ hv)) hB _ _ _

end Erdos470.Elementary
end
end

/- ## ResidueSpacing -/
section
/-
# Spacing after restriction to two residue classes

Dividing the phase by v reduces the spacing by v. We may retain the
original upper bound for the whole phase range, which costs one factor
of v in the geometric-sum estimate.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice

variable {X M m n c i j K ℓ w u v R : ℕ}

private lemma slope_error (hℓ : 1 ≤ ℓ) (hj : j*ℓ ≤ m) (hm : 0 < m) (X : ℕ) :
    |cellAngle X j m - (j:ℝ)*X/(m:ℝ)^2| ≤ 1/(ℓ:ℝ) := by
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hu : (j:ℝ)/m ≤ 1/(ℓ:ℝ) := by
    rw [div_le_div_iff₀ hm' hp, one_mul]
    exact_mod_cast hj
  have he : |(↑(X/m:ℕ):ℝ)-(X:ℝ)/m| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le)]
    linarith [quotient_upper X hm]
  unfold cellAngle
  rw [show (j:ℝ)*↑(X/m:ℕ)/m-j*X/(m:ℝ)^2 =
      (j:ℝ)/m*(↑(X/m:ℕ)-X/(m:ℝ)) by field_simp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/m)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (j:ℝ)/m)).trans
    (by rw [mul_one]; exact hu)

private lemma slope_distance (hM : 1 ≤ M) (hm : M ≤ m) (hn : n ≤ 2*M)
    (hmn : m + ℓ ≤ n) (X j : ℕ) :
    (j:ℝ)*X/(n:ℝ)^2 + (j:ℝ)*X*ℓ/(8*(M:ℝ)^3) ≤ (j:ℝ)*X/(m:ℝ)^2 := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm₂ : (m:ℝ) ≤ 2*M := by exact_mod_cast (by omega : m ≤ 2*M)
  have hn₂ : (n:ℝ) ≤ 2*M := by exact_mod_cast hn
  have h₁ : (ℓ:ℝ) ≤ n - (m:ℝ) := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hmn
  have h₂ : 2*(M:ℝ) ≤ n + (m:ℝ) := by exact_mod_cast (by omega : 2*M ≤ n + m)
  have hn₀ : 0 ≤ (n:ℝ)-m := (Nat.cast_nonneg _).trans h₁
  rw [add_comm, ← le_sub_iff_add_le]
  calc
    _ = (j:ℝ)*X*ℓ*(2*M) / ((2*(M:ℝ))^2*(2*M)^2) := by field_simp; ring
    _ ≤ (j:ℝ)*X*(n-m:ℝ)*(n+m:ℝ) / ((m:ℝ)^2*(n:ℝ)^2) := by gcongr
    _ = _ := by field_simp; ring

private lemma res_geom_sum (hM : 1 ≤ M) (hMX : M ≤ X) (hs : M^2 ≤ 2*X)
    (hℓ : 1 ≤ ℓ) (hw : 2*ℓ ≤ M) (hℓw : ℓ ≤ w) (hv : 1 ≤ v) (hr : j*ℓ ≤ M) (hd : j*X*ℓ^2 ≤ M^3)
    (hj : 1 ≤ j) :
    (∑ c ∈ range (M/w), geom ℓ (cellAngle X j (cellStart M w c)/v)) ≤
      10000 * v * (M:ℝ)*logScale X/ℓ := by
  let P := (j:ℝ)*X/(M:ℝ)^2
  let d := (j:ℝ)*X*ℓ/(8*(M:ℝ)^3)/v
  let f (c : ℕ) := (j:ℝ)*X/(cellStart M w c:ℝ)^2/v
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hx : (0:ℝ) < X := by exact_mod_cast (hM.trans hMX)
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hv₀ := zero_lt_one.trans_le hv'
  have hd' : 0 < d := by unfold d; positivity
  have hP : 1/2 ≤ P := by
    unfold P
    rw [le_div_iff₀ (by positivity)]
    have hu : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    nlinarith [show (M:ℝ)^2 ≤ 2*X by exact_mod_cast hs]
  have hdℓ : (ℓ:ℝ)*d ≤ 1 := by
    unfold d
    apply le_trans (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hv') hp.le)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [show (j:ℝ)*X*ℓ^2 ≤ (M:ℝ)^3 by exact_mod_cast hd,
      show 0 ≤ (M:ℝ)^3 by positivity]
  have hf (c : ℕ) (hc : c ∈ range (M/w)) : 0 ≤ f c ∧ f c ≤ P := by
    unfold f P
    refine ⟨by positivity, ?_⟩
    apply (div_le_self (by positivity) hv').trans
    have := (cellStart_bounds hc).1
    gcongr
  have hsep (i : ℕ) (hi : i ∈ range (M/w)) (k : ℕ) (hk : k ∈ range (M/w))
      (hik : i < k) : f k + d ≤ f i := by
    unfold f d
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hv₀.le
    apply slope_distance hM (cellStart_bounds hi).1
    · have := (cellStart_bounds hk).2
      omega
    · have ht := Nat.mul_le_mul_right w (show i+1 ≤ k from hik)
      rw [Nat.add_mul, Nat.one_mul] at ht
      unfold cellStart
      omega
  have hy (c : ℕ) (hc : c ∈ range (M/w)) : |cellAngle X j (cellStart M w c)/v - f c| ≤ 1/(ℓ:ℝ) :=
    by
      unfold f
      rw [← sub_div,abs_div,abs_of_pos hv₀]
      exact (div_le_self (abs_nonneg _) hv').trans
        (slope_error hℓ (hr.trans (cellStart_bounds hc).1) (hM.trans (cellStart_bounds hc).1) X)
  apply (geom_perturbed hℓ (by omega : ℓ ≤ 2*X+2) hd' hP hdℓ hf hsep hy).trans
  have he : 100 * P / d = 800*v*(M:ℝ)/ℓ := by unfold P d; field_simp; ring
  rw [he, div_mul_eq_mul_div]
  have := logScale_pos X
  gcongr
  norm_num

def resAngle (X u v j m : ℕ) :=
  (j:ℝ) * (↑(u*(X/m):ℕ):ℝ) / (↑(m*v):ℝ)

def resProgressionLoss (X ℓ K u v m : ℕ) :=
  (ℓ:ℝ)*logScale X/K + ∑ j ∈ Icc 1 K, (j:ℝ)⁻¹ * geom ℓ (resAngle X u v j m)

theorem resProgressionLoss_nonneg (X ℓ K u v m : ℕ) :
    0 ≤ resProgressionLoss X ℓ K u v m := by
  have := logScale_pos X
  exact add_nonneg (by positivity)
    (sum_nonneg fun _ _ => mul_nonneg (by positivity) (geom_nonneg _ _))

theorem resProgressionLoss_sum (hM : 1 ≤ M) (hMX : M ≤ X) (hs : M^2 ≤ 2*X)
    (hℓ : 1 ≤ ℓ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : u ≤ R^2) (hv' : v ≤ R^2)
    (hw : 2*ℓ ≤ M) (hb : 2*K ≤ M) (hr : K*R^2*ℓ ≤ M) (hd : K*R^2*X*ℓ^2 ≤ M^3) :
    (∑ c ∈ range (M/(u*ℓ)), resProgressionLoss X ℓ K u v (cellStart M (u*ℓ) c)) ≤
      M*logScale X * ((1:ℝ)/K + 10000*(R:ℝ)^2*logScale X/ℓ) := by
  have hlog := logScale_pos X
  simp only [resProgressionLoss, sum_add_distrib, sum_const, nsmul_eq_mul, card_range]
  have hw' : ℓ ≤ u*ℓ := Nat.le_mul_of_pos_left _ hu
  rw [mul_add]
  apply add_le_add
  · have he : (↑(M/(u*ℓ):ℕ):ℝ)*ℓ ≤ M := by
      exact_mod_cast (Nat.mul_le_mul_left (M/(u*ℓ)) hw').trans (Nat.div_mul_le_self M (u*ℓ))
    exact le_trans (le_of_eq (show (↑(M/(u*ℓ):ℕ):ℝ)*((ℓ:ℝ)*logScale X/K) =
      ((↑(M/(u*ℓ):ℕ):ℝ)*ℓ)*logScale X*(1/(K:ℝ)) by ring)) (by gcongr)
  · rw [sum_comm]
    apply le_trans _ (le_of_eq (show logScale X * (10000*(R:ℝ)^2*M*logScale X/ℓ) =
      M*logScale X*(10000*(R:ℝ)^2*logScale X/ℓ) by ring))
    apply le_trans _ (mul_le_mul_of_nonneg_right (sum_reciprocals (by omega : K ≤ 2*X+2))
      (by positivity : 0 ≤ 10000*(R:ℝ)^2*M*logScale X/ℓ))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he (m : ℕ) : resAngle X u v j m = cellAngle X (j*u) m/v := by
      simp only [resAngle,cellAngle,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
      ring
    simp_rw [he]
    have hju := Nat.mul_le_mul hj' hu'
    apply (res_geom_sum hM hMX hs hℓ hw hw' hv
      ((Nat.mul_le_mul_right ℓ hju).trans hr)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hju)).trans hd) (Nat.mul_pos hj hu)).trans
    have hv₀ : (v:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hv'
    gcongr

end Erdos470.Elementary
end
end

/- ## ResidueCells -/
section
/-
# Complete cells of length uℓ

Exactly ℓ rows of such a cell belong to a prescribed class modulo u.
For the frozen rows in that class the progression step is u floor(X/m),
with period mv.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {X H M A B R ℓ K m n t a b u v i j : ℕ} {g : ℕ → ℝ} {F L : ℝ}

theorem offset_inside (hu : 1 ≤ u) (ht : t < ℓ) (m i : ℕ) :
    residueOffset u m i + u*t < u*ℓ := by
  have hh := Nat.mul_le_mul_left u (show t+1 ≤ ℓ from ht)
  rw [Nat.mul_add,Nat.mul_one] at hh
  have := residueOffset_lt hu m i
  omega

theorem sum_offset (hu : 1 ≤ u) (m i ℓ : ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ range (u*ℓ), if m+z ≡ i [MOD u] then f z else 0) =
      ∑ t ∈ range ℓ, f (residueOffset u m i + u*t) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun t _ => residueOffset u m i + u*t)
  · intro t ht
    refine mem_filter.mpr ⟨mem_range.mpr (offset_inside hu (mem_range.mp ht) _ _),?_⟩
    rw [← Nat.add_assoc]
    exact Nat.ModEq.trans (show m + residueOffset u m i + u*t ≡ m + residueOffset u m i [MOD u]
      from Nat.add_mul_mod_self_left _ _ _) (residueOffset_spec hu m i)
  · intro t _ t' _ he
    exact Nat.eq_of_mul_eq_mul_left hu (Nat.add_left_cancel he)
  · intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    have hd : z ≡ residueOffset u m i [MOD u] :=
      Nat.ModEq.add_left_cancel' m (he.trans (residueOffset_spec hu m i).symm)
    have heq : z % u = residueOffset u m i :=
      hd.trans (Nat.mod_eq_of_lt (residueOffset_lt hu m i))
    have hl : z/u < ℓ := (Nat.div_lt_iff_lt_mul hu).mpr
      (by rw [Nat.mul_comm]; exact mem_range.mp hz')
    exact ⟨z/u,mem_range.mpr hl,by rw [← heq]; exact Nat.mod_add_div z u⟩
  · intros; rfl

private lemma res_frozen_mean (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hm : M ≤ m) (hm' : m ≤ 2*M)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hv' : v ≤ R^2) (hMX : M*R^2 ≤ X)
    (hB : 2*H/M ≤ B) (hw : 2*(u*ℓ) ≤ M) (hK : 1 ≤ K) (hb : 2*K ≤ M)
    (a b i j : ℕ) :
    |∑ t ∈ range ℓ, (restrictedFrozen X H g a b v j m (residueOffset u m i + u*t) -
      (v:ℝ)⁻¹ * cellMean X H g a b m)| ≤
      4*(M:ℝ)*R^2*((B:ℝ)+1)*variation F L * resProgressionLoss X ℓ K u v m := by
  have hm₀ := hm.trans (Nat.le_mul_of_pos_right m hv)
  have hm₁ : m*v ≤ 2*M*R^2 := Nat.mul_le_mul hm' hv'
  have hm₂ : m*v ≤ 2*X := by
    rw [Nat.mul_assoc] at hm₁
    omega
  have : NeZero (m*v) := ⟨by omega⟩
  have he := progression_mean hK (hb.trans hm₀) (by omega : m*v ≤ 2*X+2)
    (resPeriodic_diff h hM hm hv hB a b (residueOffset u m i) j) ℓ (u*(X/m))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  let P := resPeriodic X H g a b m v (residueOffset u m i) j
  have hr (t : ℕ) (ht : t ∈ range ℓ) :
      (↑(restrictedFrozen X H g a b v j m (residueOffset u m i + u*t) -
        (v:ℝ)⁻¹ * cellMean X H g a b m):ℂ) =
        P ((t:ZMod (m*v))*((u*(X/m):ℕ):ZMod (m*v))) - hat P 0 := by
    rw [Complex.ofReal_sub, resPeriodic_row h hX hM hm hw (offset_inside hu
      (mem_range.mp ht) m i)]
    unfold P
    rw [resPeriodic_mean]
  rw [sum_congr rfl hr]
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (resProgressionLoss_nonneg _ _ _ _ _ _)
  have := h.var_nonneg
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm₁ : (↑(m*v):ℝ) ≤ 2*M*R^2)
    (by positivity : 0 ≤ 2*((B:ℝ)+1)*variation F L)).trans_eq (by ring)

def resDifference (X H : ℕ) (g : ℕ → ℝ) (a b u v i j m : ℕ) :=
  (if m ≡ i [MOD u] then restrictedRow X H g a b v j m else 0) -
  ((u:ℝ)*v)⁻¹ * meanRow X H g a b m

theorem resDifference_sum (X H M : ℕ) (g : ℕ → ℝ) (a b u v i j : ℕ) :
    (∑ m ∈ Ico M (2*M), resDifference X H g a b u v i j m) =
    resSum (Ico M (2*M)) u i (restrictedRow X H g a b v j) -
    ((u:ℝ)*v)⁻¹ * (∑ m ∈ Ico M (2*M), meanRow X H g a b m) := by
  simp only [resDifference,resSum,sum_sub_distrib,← mul_sum,sum_filter]

def partialCost (H M B : ℕ) (F : ℝ) :=
  ((B:ℝ)+1)*F^4 + (2*(H:ℝ)+1)*F^4/M

private lemma inv_one (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ((u:ℝ)*v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.mul_pos hu hv)

theorem res_partial (h : Window X H g F L)
    (hM : 1 ≤ M) (hm : M ≤ m) (hu : 1 ≤ u) (hv : 1 ≤ v) (hB : 2*H/M ≤ B)
    (a b i j : ℕ) : |resDifference X H g a b u v i j m| ≤ partialCost H M B F := by
  rw [resDifference,partialCost]
  apply (abs_sub _ _).trans
  apply add_le_add
  · split
    · rw [restrictedRow,resSum]
      exact subset_row_le h hM hB hm a b
    · rw [abs_zero]; positivity
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((u:ℝ)*v)⁻¹)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (inv_one hu hv)).trans
    rw [meanRow,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹),div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (by exact_mod_cast hM) (Nat.cast_le.mpr hm))
      (h.corr_bound _ _) (abs_nonneg _) (by positivity)

def resRowCost (X H M A B w : ℕ) (F L : ℝ) :=
  2*((B:ℝ)+1)*variation F L*drift X M A B w +
  (2*(H:ℝ)+1)*(variation F L*drift X M A B w/M + F^4*w/(M:ℝ)^2)

private lemma cell_split (hu : 1 ≤ u) (f z y : ℕ → ℝ) (m i v ℓ : ℕ) (Y : ℝ) :
    (∑ r ∈ range (u*ℓ), ((if m+r ≡ i [MOD u] then f r else 0) -
      ((u:ℝ)*v)⁻¹ * y r)) =
    ((∑ t ∈ range ℓ, (f (residueOffset u m i + u*t) - z (residueOffset u m i + u*t))) +
      ∑ r ∈ range (u*ℓ), ((u:ℝ)*v)⁻¹ * (Y - y r)) +
    ∑ t ∈ range ℓ, (z (residueOffset u m i + u*t) - (v:ℝ)⁻¹*Y) := by
  have hup : 0 < (u:ℝ) := by exact_mod_cast hu
  rw [sum_sub_distrib,sum_offset hu]
  simp only [sum_sub_distrib,mul_sub,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  field_simp
  ring

theorem res_full (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hm : M ≤ m) (hm' : m ≤ 2*M)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : u ≤ R^2) (hv' : v ≤ R^2) (hMX : M*R^2 ≤ X)
    (hB : 2*H/M ≤ B) (hw : 2*(R^2*ℓ) ≤ M) (hK : 1 ≤ K) (hk : 2*K ≤ M)
    (ha : a ≤ A) (hb : b ≤ B) (i j : ℕ) :
    |∑ r ∈ range (u*ℓ), resDifference X H g a b u v i j (m+r)| ≤
      (↑(u*ℓ):ℝ) * resRowCost X H M A B (R^2*ℓ) F L +
      4*(M:ℝ)*R^2*((B:ℝ)+1)*variation F L * resProgressionLoss X ℓ K u v m := by
  have hh := Nat.mul_le_mul_right ℓ hu'
  have hw' := (Nat.mul_le_mul_left 2 hh).trans hw
  have herr (t : ℕ) (ht : t ∈ range ℓ) :
      |restrictedRow X H g a b v j (m+(residueOffset u m i+u*t)) -
        restrictedFrozen X H g a b v j m (residueOffset u m i+u*t)| ≤
      2*((B:ℝ)+1)*variation F L * drift X M A B (R^2*ℓ) :=
    restricted_freeze h hM hm hB ((offset_inside hu (mem_range.mp ht) m i).trans_le hh) ha hb
  have hthaw (r : ℕ) (hr : r ∈ range (u*ℓ)) :
      |((u:ℝ)*v)⁻¹ * (cellMean X H g a b m - meanRow X H g a b (m+r))| ≤
      (2*(H:ℝ)+1) * (variation F L * drift X M A B (R^2*ℓ) / M +
        F^4 * (↑(R^2*ℓ):ℝ) / (M:ℝ)^2) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((u:ℝ)*v)⁻¹)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_one hu hv)).trans
      (h.thaw_error hM hm ((mem_range.mp hr).trans_le hh) ha hb)
  unfold resDifference
  rw [cell_split hu (fun r => restrictedRow X H g a b v j (m+r))
    (restrictedFrozen X H g a b v j m) (fun r => meanRow X H g a b (m+r)) m i v ℓ
    (cellMean X H g a b m)]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans ?_) (res_frozen_mean h hX hM hm hm' hu hv hv'
    hMX hB hw' hK hk a b i j)
  rw [resRowCost,mul_add]
  apply add_le_add
  · apply (abs_sum_card herr).trans
    rw [card_range]
    have := h.var_nonneg
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hu))
      (by unfold drift; positivity)
  · simpa only [card_range] using abs_sum_card hthaw

end Erdos470.Elementary
end
end

/- ## ResidueBlock -/
section
/-
# Summing complete and partial cells

A single bound applies to all pairs of moduli up to R². The grid
length, progression length and Fourier degree are global for the block.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Lattice

variable {X H M A B R ℓ K : ℕ} {g : ℕ → ℝ} {F L : ℝ}

private lemma blocks_eq (f : ℕ → ℝ) (M ℓ C : ℕ) :
    (∑ m ∈ Ico M (cellStart M ℓ C), f m) =
      ∑ c ∈ range C, ∑ t ∈ range ℓ, f (cellStart M ℓ c + t) := by
  induction C with
  | zero => simp [cellStart]
  | succ C ih =>
    have he : cellStart M ℓ (C+1) = cellStart M ℓ C + ℓ := by
      simp [cellStart, Nat.add_mul, Nat.add_assoc]
    rw [sum_range_succ, ← ih, he, ← sum_Ico_consecutive f
      (show M ≤ cellStart M ℓ C from Nat.le_add_right _ _) (Nat.le_add_right _ _),
      sum_Ico_eq_sum_range f (cellStart M ℓ C), Nat.add_sub_cancel_left]

private lemma blocks_bound {f R : ℕ → ℝ} {T S : ℝ} (hℓ : 1 ≤ ℓ) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hpartial : ∀ m, M ≤ m → |f m| ≤ T)
    (hfull : ∀ c ∈ range (M/ℓ),
      |∑ t ∈ range ℓ, f (cellStart M ℓ c+t)| ≤ ℓ*S + R c) :
    |∑ m ∈ Ico M (2*M), f m| ≤ ℓ*T + M*S + ∑ c ∈ range (M/ℓ), R c := by
  let n := cellStart M ℓ (M/ℓ)
  have hn : M ≤ n := Nat.le_add_right _ _
  have hm : n ≤ 2*M := by
    unfold n cellStart
    have := Nat.div_mul_le_self M ℓ
    omega
  have he : 2*M - n ≤ ℓ := by
    unfold n cellStart
    have := Nat.lt_div_mul_add (a := M) hℓ
    omega
  have ht : |∑ m ∈ Ico n (2*M), f m| ≤ ℓ*T := by
    apply (abs_sum_card (s := Ico n (2*M))
      (fun m hm => hpartial m (hn.trans (mem_Ico.mp hm).1))).trans
    rw [Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hT
  rw [← sum_Ico_consecutive f hn hm, add_comm (∑ _ ∈ Ico M n, _), add_assoc]
  apply (abs_add_le _ _).trans
  refine add_le_add ht ?_
  unfold n
  rw [blocks_eq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hfull).trans
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self M ℓ) hS)
    (le_refl _)

structure ResReady (X H M B R ℓ K : ℕ) : Prop where
  positive : 1 ≤ M
  short : M ≤ X
  square : M^2 ≤ 2*X
  period : M*R^2 ≤ X
  shift : 2*H/M ≤ B
  length : 1 ≤ ℓ
  width : 2*(R^2*ℓ) ≤ M
  modes : 1 ≤ K
  degree : 2*K ≤ M
  rounding : K*R^2*ℓ ≤ M
  step : K*R^2*X*ℓ^2 ≤ M^3

def resCellLoss (X H M A B R ℓ K : ℕ) (F L : ℝ) :=
  (R:ℝ)^2*ℓ*partialCost H M B F + M*resRowCost X H M A B (R^2*ℓ) F L +
  4*(M:ℝ)*R^2*((B:ℝ)+1)*variation F L *
    (M*logScale X * (1/(K:ℝ) + 10000*(R:ℝ)^2*logScale X/ℓ))

theorem resCellLoss_nonneg (h : Window X H g F L) (M A B R ℓ K : ℕ) :
    0 ≤ resCellLoss X H M A B R ℓ K F L := by
  have := h.var_nonneg
  have := logScale_pos X
  unfold resCellLoss partialCost resRowCost drift
  positivity

theorem row_approx (h : Window X H g F L) (hX : 2*H ≤ X) (r : ResReady X H M B R ℓ K)
    (A : ℕ) : RowApprox X H M A B R g (resCellLoss X H M A B R ℓ K F L) := by
  intro a b ha hb u v i j hu hu' hv hv'
  have hw : 2*ℓ ≤ M := by
    exact (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (hu.trans hu'))).trans r.width
  have hD := resProgressionLoss_sum r.positive r.short r.square r.length hu hv hu' hv' hw
    r.degree r.rounding r.step
  let Z := 4*(M:ℝ)*R^2*((B:ℝ)+1)*variation F L
  have hV := h.var_nonneg
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hT : 0 ≤ partialCost H M B F := by unfold partialCost; positivity
  have hS : 0 ≤ resRowCost X H M A B (R^2*ℓ) F L := by unfold resRowCost drift; positivity
  rw [← resDifference_sum, resCellLoss]
  apply le_trans (blocks_bound (R := fun c => Z * resProgressionLoss X ℓ K u v
    (cellStart M (u*ℓ) c)) (Nat.mul_pos hu r.length) hT hS
    (fun m hm => res_partial h r.positive hm hu hv r.shift a b i j) ?_)
  · rw [← mul_sum]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul_right ℓ hu') hT) (le_refl _))
      (mul_le_mul_of_nonneg_left hD hZ)
  · intro c hc
    obtain ⟨hm,hm'⟩ := cellStart_bounds hc
    exact res_full h hX r.positive hm (by omega) hu hv hu' hv' r.period r.shift
      r.width r.modes r.degree ha hb i j

end Erdos470.Elementary
end
end

/- ## WeightedRows -/
section
/-
# Uniform row bounds without a logarithm in the ambient scale

Small rows are summed using an inverse square root. The cutoff ensures
that the remaining reciprocal mass is bounded solely in terms of d.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice

variable {N : ℕ} [NeZero N] {X H M A B : ℕ} {d P : ℝ} {α β : ℕ → ℝ}

theorem sum_sqrt_inv (n : ℕ) :
    ∑ i ∈ Icc 1 n, (Real.sqrt (i:ℝ))⁻¹ ≤ 2 * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  let G (i : ℕ) := 2 * Real.sqrt (↑(i-1):ℝ)
  have he : ∑ i ∈ Icc 1 n, (G (i+1)-G i) = 2 * Real.sqrt n := by
    rw [sum_Icc_sub hn]
    simp [G]
  rw [← he]
  refine sum_le_sum fun i hi => ?_
  have hi' := (mem_Icc.mp hi).1
  have his : 0 < (i:ℝ) := by exact_mod_cast hi'
  rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr his)]
  simp only [G,Nat.add_sub_cancel]
  have hei : (↑(i-1):ℝ) = (i:ℝ)-1 := by rw [Nat.cast_sub hi',Nat.cast_one]
  nlinarith only [sq_nonneg (Real.sqrt (i:ℝ)-Real.sqrt (↑(i-1):ℝ)),
    Real.sq_sqrt his.le, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (i-1)),hei]

theorem wide_reciprocal (hH : 0 < (H:ℝ)) (hd : 0 < d) :
    ∑ u ∈ wideRows N H (d^2), (u.val:ℝ)⁻¹ ≤ 2*d^2 := by
  apply (sum_le_card_nsmul _ _ ((H:ℝ)/d^2)⁻¹ fun u hu =>
    inv_anti₀ (by positivity) (mem_filter.mp hu).2).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right wideRows_card (by positivity : 0 ≤ ((H:ℝ)/d^2)⁻¹)).trans_eq
  field_simp

theorem wide_size (hH : 0 < (H:ℝ)) (hd : 0 < d) (hp : 1 ≤ P)
    (ha : ShiftWeight A P α) (hb : ShiftWeight B P β)
    {u : ZMod N} (hu : u ∈ wideRows N H (d^2)) (X M : ℕ) :
    rowSize α β (slabRows X M A u.val) B u.val ≤
      ((H:ℝ)/d^2)⁻¹ * ((P*A)*(P*B)) := by
  have hp' := zero_lt_one.trans_le hp
  unfold rowSize
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact inv_anti₀ (by positivity) (mem_filter.mp hu).2
  · exact mul_le_mul (ha.total hp (filter_subset _ _)) (hb.total hp (Subset.rfl))
      (by positivity) (by positivity)

private lemma discard_row (hX : 0 < X) (hp : 1 ≤ P)
    (ha : ShiftWeight A P α) (hb : ShiftWeight B P β) {u : ℕ} (hu : 1 ≤ u) (M : ℕ) :
    rowSize α β (slabRows X M A u) B u ≤
      Real.sqrt (2*M/(X:ℝ) * (P*A)) * (P*B) * (Real.sqrt (u:ℝ))⁻¹ := by
  have hut : 0 < (u:ℝ) := by exact_mod_cast hu
  have hpu := Real.sqrt_pos.mpr hut
  have hp' := zero_lt_one.trans_le hp
  have he : ∑ i ∈ slabRows X M A u, |α i| ≤
      Real.sqrt (2*M/(X:ℝ) * (P*A)) * Real.sqrt (u:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hut.le]
    apply (ha.local_sq (filter_subset _ _)).trans
    exact (mul_le_mul_of_nonneg_right (slabRows_size hX M A u) (by positivity)).trans_eq (by ring)
  unfold rowSize
  apply (mul_le_mul_of_nonneg_left (mul_le_mul he (hb.total hp Subset.rfl)
    (by positivity) (by positivity)) (by positivity : 0 ≤ (u:ℝ)⁻¹)).trans_eq
  field_simp
  rw [Real.sq_sqrt hut.le]
  ring

theorem discard_size (hX : 0 < X) (hd : 0 < d) (hp : 1 ≤ P)
    (ha : ShiftWeight A P α) (hb : ShiftWeight B P β) (M H : ℕ) :
    ∑ u ∈ gridRows N H \ wideRows N H (d^2),
      rowSize α β (slabRows X M A u.val) B u.val ≤
      Real.sqrt (2*M/(X:ℝ)*(P*A)) * (P*B) * (2 * Real.sqrt ((H:ℝ)/d^2)) := by
  have hp' := zero_lt_one.trans_le hp
  apply le_trans (sum_le_sum fun u hu =>
    discard_row hX hp ha hb (mem_gridRows.mp (mem_sdiff.mp hu).1).1 M)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_injective_nat (f := fun i => (Real.sqrt (i:ℝ))⁻¹) ZMod.val
    (t := Icc 1 ⌊(H:ℝ)/d^2⌋₊) ?_ (ZMod.val_injective N).injOn (fun _ _ => by positivity)).trans
  · apply (sum_sqrt_inv _).trans
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le (by positivity))) (by positivity)
  · intro u hu
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hu
    have he : (u.val:ℝ) ≤ H/d^2 := le_of_not_ge fun h => hn (mem_filter.mpr ⟨hg,h⟩)
    exact mem_Icc.mpr ⟨(mem_gridRows.mp hg).1,Nat.le_floor he⟩

end Erdos470.Elementary
end
end

/- ## WeightedDyadic -/
section
/-
# Dyadic split with coefficient majorants

Each product is assigned to a half with one factor at most √(X+H).
Only that factor is subdivided.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction

variable {X H U : ℕ} {g a b w : ℕ → ℝ}
variable {E : ℝ}

private lemma dyadic_abs_le (lo : ℕ) (f : ℕ → ℝ)
    (h : ∀ M, lo ≤ M → |∑ m ∈ Ico M (2*M), f m| ≤ E) (D : ℕ) :
    |∑ m ∈ Ico lo (2^D * lo), f m| ≤ D * E := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h₁ : lo ≤ 2^D * lo := Nat.le_mul_of_pos_left lo (by positivity)
    have h₂ : 2^D * lo ≤ 2 * (2^D * lo) := by omega
    rw [show 2^(D+1)*lo = 2*(2^D*lo) by ring, ← sum_Ico_consecutive f h₁ h₂,
      Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (h _ h₁))

private def low (L : ℕ) (a : ℕ → ℝ) (m : ℕ) := if m ≤ L then a m else 0

private def high (L : ℕ) (a : ℕ → ℝ) (m : ℕ) := if L < m then a m else 0

private lemma low_bound (L : ℕ) (ha : ∀ m, |a m| ≤ w m) (m : ℕ) :
    |low L a m| ≤ w m := by
  unfold low
  split
  · exact ha _
  · rw [abs_zero]; exact (abs_nonneg _).trans (ha m)

private lemma high_bound (L : ℕ) (ha : ∀ m, |a m| ≤ w m) (m : ℕ) :
    |high L a m| ≤ w m := by
  unfold high
  split
  · exact ha _
  · rw [abs_zero]; exact (abs_nonneg _).trans (ha m)

private lemma one_side {D : ℕ} (hD : X+H < 2^D * (U+1)) (hE : 0 ≤ E)
    (ha : ∀ m, |a m| ≤ w m) (hb : ∀ n, |b n| ≤ w n)
    (hblock : ∀ M, U < M → M ≤ (X+H).sqrt → ∀ c d : ℕ → ℝ,
      (∀ m, |c m| ≤ w m) → (∀ n, |d n| ≤ w n) →
      |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H), c m * d n * productWeight X H g m n| ≤ E) :
    |∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H),
     low (X+H).sqrt a m * b n * productWeight X H g m n| ≤ D * E := by
  let f (m : ℕ) := ∑ n ∈ Icc 1 (X+H),
      low (X+H).sqrt a m * high U b n * productWeight X H g m n
  have he : (∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H),
       low (X+H).sqrt a m * b n * productWeight X H g m n) =
      ∑ m ∈ Ico (U+1) (2^D * (U+1)), f m := by
    calc
      _ = ∑ m ∈ Icc (U+1) (X+H), f m := by
        refine sum_congr rfl fun m _ => ?_
        unfold f
        simp only [high, mul_ite, ite_mul, zero_mul, mul_zero, ← sum_filter]
        have hset : (Icc 1 (X+H)).filter (U < ·) = Icc (U+1) (X+H) := by
          ext n
          simp only [mem_filter, mem_Icc]
          omega
        rw [hset]
      _ = _ := by
        apply sum_subset
        · intro m hm
          obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm
          exact mem_Ico.mpr ⟨hlo,hhi.trans_lt hD⟩
        · intro m hm hnm
          simp only [mem_Icc,mem_Ico] at hm hnm
          have hs := Nat.sqrt_le_self (X+H)
          have hbig : ¬m ≤ (X+H).sqrt := by omega
          simp [f, low, hbig]
  rw [he]
  apply dyadic_abs_le
  intro M hM
  by_cases hsmall : M ≤ (X+H).sqrt
  · exact hblock M hM hsmall _ _ (low_bound _ ha) (high_bound _ hb)
  · have hzero : ∑ m ∈ Ico M (2*M), f m = 0 := by
      refine sum_eq_zero fun m hm => ?_
      have hbig : ¬m ≤ (X+H).sqrt := hsmall ∘ (mem_Ico.mp hm).1.trans
      simp [f, low, hbig]
    rwa [hzero, abs_zero]

private lemma split_entry (X H : ℕ) (g a b : ℕ → ℝ) (m n : ℕ) :
    a m * b n * productWeight X H g m n =
    low (X+H).sqrt a m * b n * productWeight X H g m n +
    low (X+H).sqrt b n * high (X+H).sqrt a m * productWeight X H g n m := by
  rw [productWeight_comm X H g n m]
  by_cases hm : m ≤ (X+H).sqrt
  · simp [low, high, hm, not_lt_of_ge hm]
  by_cases hn : n ≤ (X+H).sqrt
  · simp [low, high, hm, hn, lt_of_not_ge hm, mul_comm]
  have hz : productWeight X H g m n = 0 := by
    apply by_contradiction
    intro h
    have hmn := (mem_Icc.mp (productWeight_support h)).2
    exact (Nat.lt_succ_sqrt (X+H)).not_ge
      ((Nat.mul_le_mul (show (X+H).sqrt.succ ≤ m by omega)
        (show (X+H).sqrt.succ ≤ n by omega)).trans hmn)
  simp [hz]

/-- Only the shorter factor needs subdivision. The second coefficient
in each block may be arbitrary on the entire positive interval. -/
theorem weighted_of_blocks {D : ℕ} (hD : X+H < 2^D * (U+1)) (hE : 0 ≤ E)
    (hblock : ∀ M, U < M → M ≤ (X+H).sqrt → ∀ c d : ℕ → ℝ,
      (∀ m, |c m| ≤ w m) → (∀ n, |d n| ≤ w n) →
      |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H), c m * d n * productWeight X H g m n| ≤ E) :
    WeightedBilinear X H U g w (2 * D * E) := by
  intro c d hc hd
  have h₁ := one_side hD hE hc hd hblock
  have h₂ := one_side hD hE hd (high_bound (X+H).sqrt hc) hblock
  rw [mul_assoc, two_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add h₁ h₂))
  rw [sum_comm (f := fun n m => low (X+H).sqrt d n * high (X+H).sqrt c m *
    productWeight X H g n m)]
  simp only [← sum_add_distrib, sum_filter]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [← split_entry]
  simp only [productWeight, mul_ite, mul_zero]

theorem depth_log (hx : 3 ≤ X) (hh : H ≤ X) :
    (Nat.log 2 (X+H):ℝ)+1 ≤ 5*Real.log X := by
  let n := Nat.log 2 (X+H)
  have hX : (0:ℝ) < X := by positivity
  have h1 : (2:ℝ)^n ≤ 2*(X:ℝ) := by
    have h := Nat.pow_log_le_self 2 (show X+H ≠ 0 by omega)
    exact_mod_cast (h.trans (by omega : X+H ≤ 2*X))
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_mul (by norm_num) hX.ne'] at hlog
  have h3 := Real.log_le_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ) ≤ X by exact_mod_cast hx)
  change (n:ℝ)+1 ≤ 5*Real.log X
  linarith only [hlog,h3,Real.log_two_lt_d9,Real.log_three_gt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem weighted_of_blocks_log (hx : 3 ≤ X) (hh : H ≤ X) (hE : 0 ≤ E)
    (hblock : ∀ M, U < M → M ≤ (X+H).sqrt → ∀ c d : ℕ → ℝ,
      (∀ m, |c m| ≤ w m) → (∀ n, |d n| ≤ w n) →
      |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H), c m * d n * productWeight X H g m n| ≤ E) :
    WeightedBilinear X H U g w (10 * E * Real.log X) := by
  have hD := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X+H)).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos U))
  apply (weighted_of_blocks hD hE hblock).mono
  rw [Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (depth_log hx hh)
    (by norm_num : (0:ℝ) ≤ 2)) hE).trans_eq (by ring)

end Erdos470.Elementary
end
end

/- ## WeightedBlock -/
section
/-
# Finite weighted Type II estimate for a single block

All errors are explicit. The hypotheses below are scalar size
conditions, positivity and average bounds on the divisor weight,
and finitely many rational quadratic-wave tests.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {N : ℕ} [NeZero N] {X H M A B R ℓ K T : ℕ}
    {g c a b : ℕ → ℝ} {C L D d δ ρ E : ℝ} {p : Parameters}

structure WeightedReady (p : Parameters) (N X H M A B R ℓ K T : ℕ)
    [NeZero N] (C L D d δ ρ E : ℝ) : Prop where
  cells : ResReady X H M B R ℓ K
  largeM : R ≤ M
  shortM : R*M ≤ H
  fit : M ≤ H
  positive : 0 < H
  sep : 2*H ≤ X
  shift : 4*M*H/(X-H) ≤ A
  width : A ≤ X
  sideA : R^4 ≤ A
  sideB : R^4 ≤ B
  pad : 4*H + 2*M*B + 1 < N
  dpos : 0 < d
  mode : 1 ≤ D
  scale : p.T = D^2
  wide : ((H:ℝ)/d^2)⁻¹ * (((C+1)*A)*((C+1)*B)) ≤ ρ
  small : Real.sqrt (2*M/(X:ℝ)*((C+1)*A)) * ((C+1)*B) *
      (2 * Real.sqrt ((H:ℝ)/d^2)) ≤ δ
  fourier : Admissible p X A B (wideRows N H (d^2)) C L E
  denom : p.denom ≤ T
  num : p.num ≤ T
  freq : p.chirpFreq/N ≤ T*(H:ℝ)/X
  error : (H:ℝ)/T ≤ N * E

def weightedCost (p : Parameters) (N X H M A B R ℓ K : ℕ)
    [NeZero N] (C L D d δ ρ E : ℝ) :=
  4 * (A*(B:ℝ)*(R:ℝ)^4 * resCellLoss X H M A B R ℓ K C L +
    (R:ℝ)^4 * slabLoss X H M A B C L +
    N * wHyperLoss p (wideRows N H (d^2)) A B D (C+1) δ ρ C L E) +
    shiftError M A B (R*C)

theorem wMoment_bound (hC : 1 ≤ C) (hc : Majorant R c C) (h : Window X H g C L)
    (hw : RationalWaves X H T g)
    (r : WeightedReady p N X H M A B R ℓ K T C L D d δ ρ E) :
    wMoment X H M g (divisorSum R c) ≤ weightedCost p N X H M A B R ℓ K C L D d δ ρ E := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast r.positive
  have hp : 1 ≤ C+1 := by linarith
  have hp' : 0 < C+1 := by linarith
  have hρ : 0 ≤ ρ := le_trans (by positivity) r.wide
  have ha : ShiftWeight A (C+1) (shiftDensity R c) := hc.shift_square r.sideA
  have hb : ShiftWeight B (C+1) (shiftDensity R c) := hc.shift_square r.sideB
  have hm := r.cells.positive
  have he := wMoment_le_shifts hm h.sep r.shift r.cells.shift
    (mul_nonneg (Nat.cast_nonneg R) h.nonneg) (wProduct_bound hc h)
  have h₁ := shift_to_mean hc (resCellLoss_nonneg h M A B R ℓ K) (row_approx h r.sep r.cells A)
  have h₂ := wMean_sub_slab h hm r.cells.square r.width B hc.shift_upper hc.shift_upper
  rw [← pow_mul,show 2*2=4 by decide] at h₂
  have h₃ := wSlab_bound h r.pad wideRows_sub r.fourier hρ
    (fun _ hu => (wide_size hh r.dpos hp ha hb hu X M).trans r.wide)
    ((discard_size h.Xpos r.dpos hp ha hb M H).trans r.small) hp ha hb r.mode r.scale
    (hw.central h (by have := r.pad; omega) r.denom r.num r.freq r.error)
  unfold weightedCost
  apply he.trans
  refine add_le_add ?_ (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [(le_abs_self _).trans h₁,(le_abs_self _).trans h₂,(le_abs_self _).trans h₃]

theorem weighted_block (hC : 1 ≤ C) (hc : Majorant R c C) (h : Window X H g C L)
    (hw : RationalWaves X H T g)
    (r : WeightedReady p N X H M A B R ℓ K T C L D d δ ρ E)
    (ha : ∀ m, |a m| ≤ divisorSum R c m) (hb : ∀ n, |b n| ≤ divisorSum R c n) :
    |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H), a m * b n * productWeight X H g m n| ^ 4 ≤
      72 * C^4 * X * H * weightedCost p N X H M A B R ℓ K C L D d δ ρ E := by
  exact (wBlock_fourth r.cells.positive r.largeM r.shortM r.fit h.sep.le hC hc ha hb).trans
    (mul_le_mul_of_nonneg_left (wMoment_bound hC hc h hw r) (by positivity))

end Erdos470.Elementary
end
end

/- ## WeightScales -/
section
/-
# Choosing one system of cutoffs for all weighted dyadic blocks

W is a fixed accuracy parameter. The divisor level R can grow without
bound. We use a second, auxiliary set of scales at level R solely to
reuse the deterministic lattice error estimates for an enlarged cell.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

structure WeightScale (X H M A B R ℓ T : ℕ) (q J a b d W C L : ℝ) : Prop where
  cut : CutScale X H M A B (R^2*ℓ) (R^2*ℓ) q J a b
    ((R:ℝ)^25) ((R:ℝ)^105) q (Real.sqrt (Real.sqrt R))
  large : 10^60 ≤ W
  tests : W^2000 ≤ T
  level : T ≤ R
  de : d = W^25
  square : M^2 ≤ 2*X
  length : 1 ≤ ℓ
  Cpos : 1 ≤ C
  Cup : C+1 ≤ W
  Lpos : 0 ≤ L
  Lup : L ≤ C*q

variable {X H M A B U R ℓ T : ℕ} {q J a b d W C L : ℝ}

namespace WeightScale
variable (h : WeightScale X H M A B R ℓ T q J a b d W C L)
include h

theorem W1 : 1 ≤ W := by linarith only [h.large]
theorem Wp : 0 < W := zero_lt_one.trans_le h.W1
theorem d1 : 1 ≤ d := h.de ▸ one_le_pow₀ h.W1
theorem dp : 0 < d := zero_lt_one.trans_le h.d1
theorem Cp : 0 < C := zero_lt_one.trans_le h.Cpos
theorem CW : C ≤ W := by linarith only [h.Cup]
theorem DW : d^4 = W^100 := by rw [h.de,← pow_mul]
theorem WR : W^2000 ≤ (R:ℝ) := h.tests.trans (Nat.cast_le.mpr h.level)
theorem WR' : W ≤ (R:ℝ) := (le_self_pow₀ h.W1 (by norm_num : 2000 ≠ 0)).trans h.WR
theorem R1 : 1 ≤ (R:ℝ) := h.W1.trans h.WR'
theorem Rp : 0 < (R:ℝ) := zero_lt_one.trans_le h.R1
theorem Rnat : 1 ≤ R := by exact_mod_cast h.R1
theorem Rlow : (R:ℝ)^4 ≤ ((R:ℝ)^25)^2 := by
  rw [← pow_mul]
  exact pow_le_pow_right₀ h.R1 (by norm_num)
theorem AR : R^4 ≤ A := by exact_mod_cast ((h.Rlow.trans h.cut.alarge).trans h.cut.Aside)
theorem BR : R^4 ≤ B := by exact_mod_cast ((h.Rlow.trans h.cut.blarge).trans h.cut.Bside)
theorem aW : W^1000 ≤ a :=
  (pow_le_pow_right₀ h.W1 (by norm_num : 1000 ≤ 2000)).trans
    (h.WR.trans ((le_self_pow₀ h.R1 (by norm_num : 4 ≠ 0)).trans (h.Rlow.trans h.cut.alarge)))
theorem bW : W^1000 ≤ b :=
  (pow_le_pow_right₀ h.W1 (by norm_num : 1000 ≤ 2000)).trans
    (h.WR.trans ((le_self_pow₀ h.R1 (by norm_num : 4 ≠ 0)).trans (h.Rlow.trans h.cut.blarge)))
theorem largeM : R ≤ M := by
  exact_mod_cast (le_self_pow₀ h.R1 (by norm_num : 4 ≠ 0)).trans (h.Rlow.trans h.cut.dm)
theorem highM : M*R^2 ≤ H := by
  have he : (R:ℝ)^2 ≤ b := (pow_le_pow_right₀ h.R1 (by norm_num : 2 ≤ 4)).trans
    (h.Rlow.trans h.cut.blarge)
  suffices (M:ℝ)*(R:ℝ)^2 ≤ H by exact_mod_cast this
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (M:ℝ))).trans_eq h.cut.bm
theorem shortM : R*M ≤ H := by
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) R)).trans h.highM

theorem cells : ResReady X H M B R ℓ ℓ := by
  have hh := h.cut.sep
  have hm := h.cut.short
  have hR := h.Rnat
  have hu : ℓ ≤ R^2*ℓ := Nat.le_mul_of_pos_left _ (by positivity)
  let N := 64*H+1
  have : NeZero N := ⟨by unfold N; omega⟩
  have hb := h.cut.ready (N := N) rfl
  refine ⟨by exact_mod_cast h.cut.m,by omega,h.square,h.highM.trans (by omega),hb.shiftB,
    h.length,hb.cellWidth,h.length,(Nat.mul_le_mul_left 2 hu).trans hb.bandWidth,?_,?_⟩
  · rw [Nat.mul_comm ℓ (R^2)]
    exact (Nat.mul_le_mul_left _ hu).trans hb.slopeRound
  · rw [Nat.mul_comm ℓ (R^2)]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)).trans hb.slopeStep

end WeightScale

private lemma fourth_root (R : ℕ) : Real.sqrt (Real.sqrt R)^4 = R := by
  rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

private lemma scale_floor {r a : ℝ} (hr : 2 ≤ r) (ha : 1 ≤ a) :
    a*r^100 ≤ (⌊a*r^102⌋₊:ℝ) := by
  have hr1 : 1 ≤ r := by linarith
  have he : 2 ≤ r^2 := hr.trans (le_self_pow₀ hr1 (by norm_num))
  have ht : 1 ≤ a*r^100 := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hr1)
  have he' := mul_le_mul_of_nonneg_left he (le_trans zero_le_one ht)
  rw [mul_assoc _ _ (r^2),← pow_add,show 100+2=102 by decide] at he'
  linarith only [Nat.lt_floor_add_one (a*r^102),ht,he']

theorem make_weight_scale (h : BilinearRange X H U R T) (hW : (10:ℝ)^60 ≤ W)
    (ht : W^2000 ≤ T) (hC : 1 ≤ C) (hc : C+1 ≤ W) (hl : 0 ≤ L) (hL : L ≤ C*H/X)
    (hM : U < M) (hs : M ≤ (X+H).sqrt) :
    ∃ A B ℓ : ℕ, WeightScale X H M A B R ℓ T
      (H/(X:ℝ)) ((H:ℝ)^2/X) (M*(H/(X:ℝ))) (H/(M:ℝ)) (W^25) W C L := by
  let q := H/(X:ℝ)
  let a := M*q
  let b := H/(M:ℝ)
  let y := Real.sqrt (Real.sqrt R)
  have hW1 : 1 ≤ W := by linarith only [hW]
  have hR : (10:ℝ)^60 ≤ R := hW.trans ((le_self_pow₀ hW1 (by norm_num : 2000 ≠ 0)).trans
    (ht.trans (Nat.cast_le.mpr h.level)))
  have hR2 : 2 ≤ (R:ℝ) := by linarith only [hR]
  have hr : 1 ≤ (R:ℝ) := by linarith only [hR]
  have hrp := zero_lt_one.trans_le hr
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (by have := h.x; omega : 1 ≤ X)
  have hx := zero_lt_one.trans_le hx1
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hm := zero_lt_one.trans_le hm1
  have hx' : 0 < X := by have := h.x; omega
  have hr' : 0 < R := by exact_mod_cast hrp
  have hy' := Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (show 0 < R^500 * X by positivity) h.lower)
  have hy1 : 1 ≤ (H:ℝ) := by exact_mod_cast hy'
  have hy := zero_lt_one.trans_le hy1
  have hq : 0 < q := by unfold q; positivity
  have hs' : M^2 ≤ 2*X := by
    rw [sq]
    exact (Nat.le_sqrt.mp hs).trans (by have := h.sep; omega)
  have ha : (R:ℝ)^500 ≤ a := by
    unfold a q
    rw [← mul_div_assoc,le_div_iff₀ hx]
    exact_mod_cast h.lower.trans (Nat.mul_le_mul_right _ hM.le)
  have hb : (R:ℝ)^250 ≤ b := by
    have hab : a ≤ 2*b := by
      unfold a q b
      have he : (M:ℝ)^2 ≤ 2*X := by exact_mod_cast hs'
      rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hx hm]
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right he hy.le).trans_eq (by ring))
    have he : 2*(R:ℝ)^250 ≤ (R:ℝ)^500 := by
      apply le_trans _ (pow_le_pow_right₀ hr (by decide : 251 ≤ 500))
      rw [show 251 = 250 + 1 by decide,pow_succ' _ 250]
      exact mul_le_mul_of_nonneg_right hR2 (by positivity)
    linarith only [he,ha,hab]
  have ha' := (pow_le_pow_right₀ hr (by norm_num : 250 ≤ 500)).trans ha
  have ha1 := (one_le_pow₀ hr).trans ha'
  have hap := zero_lt_one.trans_le ha1
  have hb1 := (one_le_pow₀ hr).trans hb
  have hbp := zero_lt_one.trans_le hb1
  have hbm : b*M = H := by unfold b; field_simp
  have hmH : M ≤ H := by
    exact_mod_cast (le_mul_of_one_le_left hm.le hb1).trans_eq hbm
  have hys : y^4 = R := fourth_root R
  have hylarge : 10^6 ≤ y := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by unfold y; positivity) (by decide : 4 ≠ 0)).mp
    rw [hys]
    exact le_trans (by norm_num) hR
  have hyd : (R:ℝ)^25 = y^100 := by rw [← hys,← pow_mul]
  have hyw : y^1000 = (R:ℝ)^250 := by rw [← hys,← pow_mul]
  have hA : ((R:ℝ)^25)^2 ≤ a := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hr (by norm_num)).trans ha'
  have hB : ((R:ℝ)^25)^2 ≤ b := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hr (by norm_num)).trans hb
  have hdm : ((R:ℝ)^25)^2 ≤ M := by
    apply hA.trans
    exact mul_le_of_le_one_right hm.le ((div_le_one hx).mpr
      (Nat.cast_le.mpr (by have := h.sep; omega : H ≤ X)))
  have hsmall : q*((H:ℝ)^2/X)*((R:ℝ)^105)^2*((R:ℝ)^25)^6 ≤ 1 := by
    have he : (R:ℝ)^500*H^3 ≤ (X:ℝ)^2 := by exact_mod_cast h.upper
    rw [show q*((H:ℝ)^2/X)*((R:ℝ)^105)^2*((R:ℝ)^25)^6 =
      (R:ℝ)^360*H^3/(X:ℝ)^2 by unfold q; ring,div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by norm_num)) (by positivity)).trans he
  let ℓ := ⌊a*(R:ℝ)^102⌋₊
  have hlower : a*(R:ℝ)^100 ≤ ℓ := scale_floor hR2 ha1
  have hℓ : 1 ≤ ℓ := by
    exact_mod_cast (one_le_mul_of_one_le_of_one_le ha1 (one_le_pow₀ hr)).trans hlower
  have hY : (↑(R^2*ℓ):ℝ) ≤ a*(R:ℝ)^104 := by
    rw [Nat.cast_mul,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ a*(R:ℝ)^102))
      (sq_nonneg (R:ℝ))).trans_eq (by ring)
  have hYlow : a*((R:ℝ)^25)^4 ≤ (↑(R^2*ℓ):ℝ) := by
    rw [← pow_mul, Nat.cast_mul,Nat.cast_pow]
    exact hlower.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr))
  refine ⟨⌊8*a⌋₊,⌊8*b⌋₊,ℓ,?_,hW,ht,h.level,rfl,hs',hℓ,hC,hc,hl,by rwa [← mul_div_assoc]⟩
  refine ⟨?_,hylarge,hyd,(le_of_eq hyw).trans ha',(le_of_eq hyw).trans hb,rfl,rfl,?_,h.sep,hmH⟩
  · refine ⟨hx1,hy1,hm1,hdm,hq,by field_simp,by ring,rfl,hbm,by field_simp,
      one_le_pow₀ hr,one_le_pow₀ hr,hA,hB,hsmall,h.log.trans (le_self_pow₀ hr (by norm_num)),
      Nat.floor_le (by positivity),Nat.floor_le (by positivity),?_,hYlow,hYlow,hq.le,?_⟩
    · exact hY.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) hap.le)
    · exact le_mul_of_one_le_left hq.le (by norm_num)
  · rw [← pow_mul]
    exact hY.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by norm_num)) hap.le)

end Erdos470.Elementary
end
end

/- ## WeightFourier -/
section
/-
# Fixed rational Fourier tests for the weighted estimate

The majorant level may increase with X. Only W, independent of X,
sets the denominator and numerator cutoffs and linear band multiplier.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary.WeightScale
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {N : ℕ} [NeZero N] {X H M A B R ℓ T : ℕ} {q J a b d W C L : ℝ}
  (h : WeightScale X H M A B R ℓ T q J a b d W C L)
include h

theorem rad : PrimeReduction.Cyclic.radius A B ((d^4)^2) ≤ 24*(d^4)^6/J := by
  unfold PrimeReduction.Cyclic.radius
  rw [← pow_mul, show 2*3=6 by norm_num]
  exact div_le_div_of_nonneg_left (by positivity) h.cut.Jp h.cut.area_low

theorem rad_le : PrimeReduction.Cyclic.radius A B ((d^4)^2) ≤ 24 := by
  apply h.rad.trans
  rw [div_le_iff₀ h.cut.Jp, h.DW, ← pow_mul]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h.W1 (by norm_num : 100*6 ≤ 1000)).trans
    (h.aW.trans h.cut.aJ)) (by norm_num)

private lemma cutA : 2*(d^4)^2 ≤ A := by
  have hw := h.Wp
  apply le_trans _ (h.aW.trans h.cut.Aside)
  rw [h.DW, ← pow_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ W by linarith only [h.large])
    (by positivity : 0 ≤ W^(100*2))).trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h.W1 (by norm_num))

private lemma cutB : 12*((d^4)^2)^3 ≤ B := by
  have hw := h.Wp
  apply le_trans _ (h.bW.trans h.cut.Bside)
  rw [h.DW, ← pow_mul, ← pow_mul]
  exact (mul_le_mul_of_nonneg_right (show 12 ≤ W by linarith only [h.large])
    (by positivity : 0 ≤ W^(100*2*3))).trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h.W1 (by norm_num))

private lemma cutDenom : 2*(d^4)^2 ≤ (⌊W^201⌋₊:ℝ) := by
  have he : W^201 = (d^4)^2 * W := by rw [h.DW, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 2) (one_le_pow₀ (n := 4) h.d1)
  nlinarith only [Nat.lt_floor_add_one (W^201), he, hd,
    mul_le_mul_of_nonneg_left h.large (sq_nonneg (d^4))]

private lemma cutNum : 2*(d^4)^2*(d^4)^2 + PrimeReduction.Cyclic.radius A B ((d^4)^2) ≤ (⌊W^401⌋₊:ℝ) := by
  have he : W^401 = (d^4)^4 * W := by rw [h.DW, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 4) (one_le_pow₀ (n := 4) h.d1)
  linarith only [Nat.lt_floor_add_one (W^401), he, hd, h.rad_le,
    mul_le_mul_of_nonneg_left h.large (by positivity : 0 ≤ (d^4)^4)]

private lemma cutOffset {u : ZMod N} (hhi : (N:ℝ) ≤ 65*H) (hu : u ∈ wideRows N H (d^2)) :
    PrimeReduction.Cyclic.radius A B ((d^4)^2) * (N*(u.val:ℝ)/X) + 1/2 ≤ (⌊W^602⌋₊:ℝ) := by
  have hJ := h.cut.Jp
  have hx := h.cut.xp
  have hn : N*(u.val:ℝ)/X ≤ 130*J := by
    have hu' : (u.val:ℝ) ≤ 2*H := by exact_mod_cast (mem_gridRows.mp (wideRows_sub hu)).2
    calc
      _ ≤ 65*H*(2*H)/(X:ℝ) := by gcongr
      _ = _ := by rw [h.cut.Jy, ← h.cut.qx]; field_simp; ring
  apply le_trans (add_le_add (mul_le_mul h.rad hn (by positivity) (by positivity)) (le_refl _))
  rw [show 24*(d^4)^6/J*(130*J) = 3120*(d^4)^6 by field_simp; ring]
  have he : W^601 = (d^4)^6 * W := by rw [h.DW, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 6) (one_le_pow₀ (n := 4) h.d1)
  linarith only [Nat.lt_floor_add_one (W^602), he, hd,
    pow_le_pow_right₀ h.W1 (by norm_num : 601 ≤ 602),
    mul_le_mul_of_nonneg_left h.large (by positivity : 0 ≤ (d^4)^6)]

private lemma cutAngle {u : ZMod N} (hlo : (H:ℝ) ≤ N) (hu : u ∈ wideRows N H (d^2)) :
    J*(d^4) * X ≤ (d^4)^2 * (N*(u.val:ℝ)) := by
  have hd := h.dp
  have hu' : (H:ℝ)/d^4 ≤ u.val := by
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ h.d1 (by decide : 2 ≤ 4))).trans (mem_filter.mp hu).2
  calc
    _ = (d^4)^2 * (H*(H/(d^4))) := by rw [h.cut.Jy, ← h.cut.qx]; field_simp
    _ ≤ _ := by gcongr

omit [NeZero N] in
private lemma cutVariation (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    L + C * (2*Real.pi * (((⌊W^401⌋₊:ℝ)/X)*N)) ≤
      (4*(J*W^2000)/N)*(1/W^1000) := by
  have hw := h.Wp
  have hx := h.cut.xp
  have hy := h.cut.yp
  have hn := hy.trans_le hlo
  have hq := h.cut.qpos
  have hJ := h.cut.Jp
  have hp := Real.pi_pos
  have hC := h.CW
  have hC0 := h.Cp
  have hu : 65*(W + W*2*4*65*W^401) ≤ 4*W^1000 := by
    have he : W^403 = W^402 * W := by rw [← pow_succ]
    have hm : 10^6 ≤ W := by linarith only [h.large]
    have h₁ := le_self_pow₀ h.W1 (by norm_num : 402 ≠ 0)
    have h₂ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ W^402)
    have h₃ := pow_le_pow_right₀ h.W1 (by norm_num : 403 ≤ 1000)
    rw [he] at h₃
    rw [show W*2*4*65*W^401 = 520*W^402 by ring]
    linarith only [h₁,h₂,h₃,show 0 ≤ W^402 by positivity]
  calc
    _ ≤ W*q + W*(2*4*(W^401/X*(65*H))) := by
      have := Nat.floor_le (by positivity : 0 ≤ W^401)
      have := h.Lup.trans (mul_le_mul_of_nonneg_right hC hq.le)
      have := Real.pi_lt_four.le
      gcongr
    _ = (65*(W + W*2*4*65*W^401))*(q/65) := by rw [← h.cut.qx]; field_simp
    _ ≤ 4*W^1000*(q/65) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (4*(J*W^2000)/(65*H))*(1/W^1000) := by rw [h.cut.Jy]; field_simp
    _ ≤ _ := by gcongr

theorem admissible (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    Admissible (bandParams W (d^4) J) X A B (wideRows N H (d^2)) C L (1/W^1000) := by
  have hw := h.Wp
  have hJ := h.cut.Jp
  have hd := h.dp
  exact ⟨one_le_pow₀ (one_le_pow₀ (n := 4) h.d1),h.cutA,h.cutB,h.cutDenom,h.cutNum,
    mul_pos hJ (pow_pos hd _),fun _ hu => h.cutAngle hlo hu,fun _ hu => h.cutOffset hhi hu,
    mul_pos hJ (pow_pos hw _),h.cutVariation hlo hhi⟩

end Erdos470.Elementary.WeightScale
end
end

/- ## WeightReady -/
section
/-
# Verification of the row bounds and wave test ranges
-/

open Finset
noncomputable section
namespace Erdos470.Elementary.WeightScale
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {N : ℕ} [NeZero N] {X H M A B R ℓ T : ℕ} {q J a b d W C L : ℝ}
  (h : WeightScale X H M A B R ℓ T q J a b d W C L)
include h

theorem wide : ((H:ℝ)/d^2)⁻¹ * (((C+1)*A)*((C+1)*B)) ≤ 64*W^2*q*d^2 := by
  have hy := h.cut.yp
  have hd := h.dp
  have hc := h.Cp
  have hw := h.Wp
  have harea := h.cut.area
  have hJ := h.cut.Jp
  calc
    _ = ((H:ℝ)/d^2)⁻¹ * ((C+1)^2*((A:ℝ)*B)) := by ring
    _ ≤ ((H:ℝ)/d^2)⁻¹ * (W^2*(64*J)) := by
      have := h.Cup
      gcongr
    _ = _ := by rw [h.cut.Jy]; field_simp

theorem small :
    Real.sqrt (2*M/(X:ℝ)*((C+1)*A)) * ((C+1)*B) *
      (2 * Real.sqrt ((H:ℝ)/d^2)) ≤ 64*W^2*J/d := by
  have hx := h.cut.xp
  have hd := h.dp
  have hc := h.Cp
  have hw := h.Wp
  have ha := h.cut.ap
  have hb := h.cut.bp
  have hq := h.cut.qpos
  have he : Real.sqrt (2*M/(X:ℝ)*((C+1)*A)) * Real.sqrt ((H:ℝ)/d^2) ≤
      4*W*a/d := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ 2*M/(X:ℝ)*(W^2*(8*a))*((H:ℝ)/d^2) := by
        have := h.Cup.trans (le_self_pow₀ h.W1 (by norm_num : 2 ≠ 0))
        have := h.cut.Aup
        gcongr
      _ = _ := by rw [h.cut.am,← h.cut.qx]; field_simp; ring
  calc
    _ = 2 * (Real.sqrt (2*M/(X:ℝ)*((C+1)*A)) * Real.sqrt ((H:ℝ)/d^2)) *
        ((C+1)*B) := by ring
    _ ≤ 2 * (4*W*a/d) * (W*(8*b)) := by
      have := h.Cup
      have := h.cut.Bup
      gcongr
    _ = _ := by rw [h.cut.Jab]; ring

omit [NeZero N] in
private lemma test_freq (hlo : (H:ℝ) ≤ N) : J*W^2000/N ≤ T*(H:ℝ)/X := by
  have hx := h.cut.xp
  have hy := h.cut.yp
  have hw := h.Wp
  have hJ := h.cut.Jp
  calc
    _ ≤ J*T/(H:ℝ) := by have := h.tests; gcongr
    _ = _ := by rw [h.cut.Jy,← h.cut.qx]; have := h.cut.qpos; field_simp

omit [NeZero N] in
private lemma test_error (hlo : (H:ℝ) ≤ N) : (H:ℝ)/T ≤ N * (1/W^1000) := by
  have hw := h.Wp
  rw [mul_one_div]
  have := (pow_le_pow_right₀ h.W1 (by norm_num : 1000 ≤ 2000)).trans h.tests
  gcongr

theorem ready (hN : N = 64*H+1) :
    WeightedReady (bandParams W (d^4) J) N X H M A B R ℓ ℓ T C L (d^4) d
      (64*W^2*J/d) (64*W^2*q*d^2) (1/W^1000) := by
  have hw := h.Wp
  have ho := h.cut.ready hN
  obtain ⟨hlo,hhi⟩ := h.cut.group_size hN
  refine ⟨h.cells,h.largeM,h.shortM,h.cut.short,by exact_mod_cast h.cut.y,h.cut.sep,
    ho.shiftA,ho.shortA,h.AR,h.BR,ho.pad,h.dp,one_le_pow₀ h.d1,rfl,h.wide,h.small,
    h.admissible hlo hhi,?_,?_,h.test_freq hlo,h.test_error hlo⟩
  · exact Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (by positivity : 0 ≤ W^201)).trans
      ((pow_le_pow_right₀ h.W1 (by norm_num)).trans h.tests))
  · exact Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (by positivity : 0 ≤ W^401)).trans
      ((pow_le_pow_right₀ h.W1 (by norm_num)).trans h.tests))

end Erdos470.Elementary.WeightScale
end
end

/- ## WeightCharges -/
section
/-
# Deterministic costs for the enlarged cells

Write Y = R²ℓ. The enlarged comparison has cell length and Fourier
degree Y. Restoring the true degree and residue periods costs at most
R⁶, and the four divisor coefficients and weight size cost R⁸ more.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary.WeightScale
open PrimeReduction PrimeReduction.Lattice

variable {X H M A B R ℓ T : ℕ} {q J a b d W C L : ℝ}
  (h : WeightScale X H M A B R ℓ T q J a b d W C L)
include h

private lemma amp : C ≤ R*(192:ℝ) :=
  (h.CW.trans h.WR').trans (le_mul_of_one_le_right h.Rp.le (by norm_num))

private lemma lip : L ≤ R*q :=
  h.Lup.trans (mul_le_mul_of_nonneg_right (h.CW.trans h.WR') h.cut.qpos.le)

private lemma charge {n : ℕ} (hn : n ≤ 14) :
    (R:ℝ)^n * (10^40 * ((H:ℝ)*J/(R:ℝ)^25)) ≤ H*J/d := by
  have hr := h.Rp
  have hd := h.dp
  have hy := h.cut.yp
  have hj := h.cut.Jp
  have he : (10:ℝ)^40 ≤ R := le_trans (by linarith only [h.large]) h.WR'
  have hdR : d ≤ (R:ℝ) := by
    rw [h.de]
    exact (pow_le_pow_right₀ h.W1 (by norm_num)).trans h.WR
  have hu : (R:ℝ)^n * 10^40 * d ≤ (R:ℝ)^25 := by
    calc
      _ ≤ (R:ℝ)^14 * R * R := by
        have := pow_le_pow_right₀ h.R1 hn
        gcongr
      _ = (R:ℝ)^16 := by ring
      _ ≤ _ := pow_le_pow_right₀ h.R1 (by norm_num)
  field_simp
  linarith only [hu]

theorem shift : shiftError M A B (R*C) ≤ H*J/d := by
  calc
    _ ≤ shiftError M A B ((R:ℝ)^2*192) := by
      have he := mul_le_mul_of_nonneg_left h.amp h.Rp.le
      rw [← mul_assoc,← sq] at he
      have := h.Cp
      unfold shiftError
      gcongr
    _ = (R:ℝ)^8 * shiftError M A B 192 := by unfold shiftError; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h.cut.toCellScale.shift_cost
      (by positivity : 0 ≤ (R:ℝ)^8)).trans (h.charge (by decide))

theorem slab : (R:ℝ)^4 * slabLoss X H M A B C L ≤ H*J/d := by
  have h0 := h.Cp
  have h1 := h.Lpos
  have h2 := h.cut.qpos
  have h3 := h.amp
  have h4 := h.lip
  have hlog := logScale_pos X
  calc
    _ ≤ (R:ℝ)^4 * slabLoss X H M A B (R*192) (R*q) := by
      unfold slabLoss variation
      gcongr
    _ = (R:ℝ)^8 * slabLoss X H M A B 192 q := by unfold slabLoss variation; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h.cut.toCellScale.slab_cost
      (by positivity : 0 ≤ (R:ℝ)^8)).trans (h.charge (by decide))

private lemma scale_modes :
    (R:ℝ)^2 * (1/(ℓ:ℝ) + 10000*(R:ℝ)^2 * logScale X / ℓ) ≤
      (R:ℝ)^6 * (1/(↑(R^2*ℓ):ℝ) + 10000*logScale X / (↑(R^2*ℓ):ℝ)) := by
  have hr := h.Rp
  have hl : 0 < (ℓ:ℝ) := by exact_mod_cast h.length
  have hlog := logScale_pos X
  rw [Nat.cast_mul,Nat.cast_pow]
  field_simp
  nlinarith only [one_le_pow₀ (n := 2) h.R1]

private lemma scale_residue :
    (A:ℝ)*B*(R:ℝ)^4 * resCellLoss X H M A B R ℓ ℓ C L ≤
      (R:ℝ)^14 * cellLoss X H M A B (R^2*ℓ) (R^2*ℓ) 192 q := by
  have h0 := h.Cp
  have h1 := h.Lpos
  have h2 := h.cut.qpos
  have h3 := h.amp
  have h4 := h.lip
  have hlog := logScale_pos X
  let Y := R^2*ℓ
  have hdrift : 0 ≤ drift X M A B (R^2*ℓ) := by unfold drift; positivity
  have hr := h.Rp
  have hℓ : 0 < (ℓ:ℝ) := by exact_mod_cast h.length
  let P := (↑Y:ℝ)*partialCost H M B 192 + M*resRowCost X H M A B Y 192 q
  let Q := 4*(M:ℝ)*((B:ℝ)+1)*variation 192 q * (M * logScale X)
  have hp : 0 ≤ P := by unfold P partialCost resRowCost variation Y; positivity
  have hq : 0 ≤ Q := by unfold Q variation; positivity
  calc
    _ ≤ (A:ℝ)*B*R^4 * resCellLoss X H M A B R ℓ ℓ (R*192) (R*q) := by
      unfold resCellLoss partialCost resRowCost variation
      gcongr
    _ = (A:ℝ)*B*R^8 * (P + Q *
        ((R:ℝ)^2 * (1/(ℓ:ℝ) + 10000*(R:ℝ)^2*logScale X / ℓ))) := by
      unfold resCellLoss P Q partialCost resRowCost variation Y
      rw [Nat.cast_mul,Nat.cast_pow]
      ring
    _ ≤ (A:ℝ)*B*R^8 * (R^6*P + Q *
        ((R:ℝ)^6 * (1/(Y:ℝ) + 10000*logScale X / Y))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_left hp (one_le_pow₀ h.R1)) (mul_le_mul_of_nonneg_left h.scale_modes hq))
        (by positivity)
    _ = _ := by
      unfold cellLoss P Q partialCost resRowCost Y
      ring

theorem cells_cost :
    (A:ℝ)*B*(R:ℝ)^4 * resCellLoss X H M A B R ℓ ℓ C L ≤ H*J/d :=
  h.scale_residue.trans ((mul_le_mul_of_nonneg_left h.cut.toCellScale.cell_cost
    (by positivity : 0 ≤ (R:ℝ)^14)).trans (h.charge (by decide)))

end Erdos470.Elementary.WeightScale
end
end

/- ## WeightCosts -/
section
/-
# Bounds for the weighted Fourier costs

The retained rows are cut off at H/d². The geometric-sum alternative
uses threshold d⁴, so the reciprocal mass of retained rows is harmless.
The contribution from shorter rows has size proportional to 1/d.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary.WeightScale
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {N : ℕ} [NeZero N] {X H M A B R ℓ T : ℕ} {q J a b d W C L : ℝ}

private lemma exp_constant : Real.exp (4*Real.pi) ≤ 10^8 := by
  calc
    _ ≤ Real.exp ((16:ℕ)*1) := by
      rw [Real.exp_le_exp]
      push_cast
      linarith [Real.pi_lt_four]
    _ = Real.exp 1 ^ 16 := Real.exp_nat_mul 1 16
    _ ≤ 3^16 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ ≤ _ := by norm_num

private lemma strip_width (hW : 1 ≤ W) (hd : d = W^25) :
    ((⌊W^201⌋₊:ℝ)*(2*(⌊W^401⌋₊:ℝ)+1)) * (2*(⌊W^602⌋₊:ℝ)+1) *
      (1/W^1000)^2 ≤ 9/d^3 := by
  have hw := zero_lt_one.trans_le hW
  have hu (n : ℕ) : 2*(⌊W^n⌋₊:ℝ)+1 ≤ 3*W^n := by
    linarith only [Nat.floor_le (by positivity : 0 ≤ W^n), one_le_pow₀ (n := n) hW]
  calc
    _ ≤ (W^201*(3*W^401)) * (3*W^602) * (1/W^1000)^2 := by
      have := Nat.floor_le (by positivity : 0 ≤ W^201)
      have := hu 401
      have := hu 602
      gcongr
    _ = 9 / W^796 := by field_simp; ring
    _ ≤ _ := by
      rw [hd,← pow_mul]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hW (by norm_num : 25*3 ≤ 796))

variable (h : WeightScale X H M A B R ℓ T q J a b d W C L)
include h

private lemma relative : q ≤ 1/d^8 := by
  apply h.cut.relative.trans
  rw [h.de,← pow_mul,← pow_mul]
  have := h.Wp
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (((pow_le_pow_right₀ h.W1 (by norm_num)).trans h.WR).trans
      (le_self_pow₀ h.R1 (by norm_num)))

omit [NeZero N] in
private lemma row_cost (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    wRowLoss N (64*W^2*q*d^2) C L (J*d^4) ≤ 10^6 * (W^6*q/d) := by
  have hq := h.cut.qpos
  have hd := h.dp
  have hJ := h.cut.Jp
  have hy := h.cut.yp
  have hn := hy.trans_le hlo
  have hL := h.Lpos
  have hC := h.Cp
  have hw := h.Wp
  have hc := h.CW
  have ht : (2*C*L)/(4*(J*d^4)/N) ≤ 65*W^2/d^2 := by
    rw [div_div_eq_mul_div]
    calc
      _ ≤ 2*W*(W*q)*(65*H)/(4*(J*d^4)) := by
        have := h.Lup.trans (mul_le_mul_of_nonneg_right hc hq.le)
        gcongr
      _ = (2*65/4)*W^2/d^4 := by rw [h.cut.Jy]; field_simp
      _ ≤ _ := by
        have := pow_le_pow_right₀ h.d1 (by norm_num : 2 ≤ 4)
        gcongr
        norm_num
  have hr : J*d^4/(N:ℝ) ≤ 1/d^4 := by
    calc
      _ ≤ J*d^4/(H:ℝ) := by gcongr
      _ = q*d^4 := by rw [h.cut.Jy]; field_simp
      _ ≤ (1/d^8)*d^4 := mul_le_mul_of_nonneg_right h.relative (by positivity)
      _ = _ := by field_simp
  have hp := Real.pi_pos
  unfold wRowLoss
  calc
    _ ≤ 64*W^2*q*d^2*(65*W^2/d^2)^2 + 64*W^2*q*d^2*(2*4*(1/d^4))*W^4 := by
      have := Real.pi_lt_four.le
      gcongr
    _ = (64*65^2+64*2*4)*(W^6*q/d^2) := by field_simp
    _ ≤ _ := by
      have := le_self_pow₀ h.d1 (by norm_num : 2 ≠ 0)
      gcongr
      norm_num

private lemma grid_cost (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    wGridLoss (wideRows N H (d^2)) (64*W^2*J/d) (64*W^2*q*d^2) C L (J*d^4) ≤
      10^7 * (W^6*J/d) := by
  have hd := h.dp
  have hq := h.cut.qpos
  have hJ := h.cut.Jp
  have hc := h.Cp
  have hw := h.Wp
  rw [wGridLoss]
  calc
    _ ≤ (64*W^2*J/d)*W^4 + 2*H * (10^6 * (W^6*q/d)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le h.CW _) (by positivity))
        ((mul_le_mul_of_nonneg_left (h.row_cost hlo hhi) (by positivity)).trans
          (mul_le_mul_of_nonneg_right wideRows_card (by positivity)))
    _ = (64+2*10^6)*(W^6*J/d) := by rw [h.cut.Jy]; ring
    _ ≤ _ := by gcongr; norm_num

private lemma background :
    (3*(C+1)*A*B/d^4) * (∑ u ∈ wideRows N H (d^2), (u.val:ℝ)⁻¹) * C^4 ≤
      10^3 * (W^6*J/d) := by
  have hd := h.dp
  have hJ := h.cut.Jp
  have hc := h.Cp
  have hw := h.Wp
  rw [mul_assoc (3*(C+1))]
  calc
    _ ≤ (3*W^2*(64*J)/d^4)*(2*d^2)*W^4 := by
      have := h.Cup.trans (le_self_pow₀ h.W1 (by norm_num : 2 ≠ 0))
      have := h.cut.area
      have := wide_reciprocal (N := N) h.cut.yp hd
      have := h.CW
      gcongr
    _ = (3*64*2)*(W^6*J/d^2) := by field_simp
    _ ≤ _ := by
      have := le_self_pow₀ h.d1 (by norm_num : 2 ≠ 0)
      gcongr
      norm_num

omit [NeZero N] in
private lemma strip_cost (hhi : (N:ℝ) ≤ 65*H) :
    64*W^2*q*d^2 * (((⌊W^201⌋₊:ℝ)*(2*(⌊W^401⌋₊:ℝ)+1)) * (2*(⌊W^602⌋₊:ℝ)+1) *
      (Real.exp (4*Real.pi) * ((1/W^1000)^2 * (N * C^2)))) ≤ 10^19*(W^6*J/d) := by
  have hq := h.cut.qpos
  have hJ := h.cut.Jp
  have hd := h.dp
  have he := Real.exp_pos (4*Real.pi)
  have hw := h.Wp
  have hc := h.Cp
  calc
    _ = 64*W^2*q*d^2 * ((((⌊W^201⌋₊:ℝ)*(2*(⌊W^401⌋₊:ℝ)+1)) * (2*(⌊W^602⌋₊:ℝ)+1) *
          (1/W^1000)^2) * (Real.exp (4*Real.pi) * (N * C^2))) := by ring
    _ ≤ 64*W^2*q*d^2 * (9/d^3 * (10^8 * (65*H * W^4))) := by
      have := strip_width h.W1 h.de
      have := exp_constant
      have := (pow_le_pow_left₀ hc.le h.CW 2).trans (pow_le_pow_right₀ h.W1 (by norm_num : 2 ≤ 4))
      gcongr
    _ = (64*9*10^8*65)*(W^6*J/d) := by rw [h.cut.Jy]; field_simp
    _ ≤ _ := by gcongr; norm_num

theorem hyper_cost (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    N * wHyperLoss (bandParams W (d^4) J) (wideRows N H (d^2)) A B (d^4)
      (C+1) (64*W^2*J/d) (64*W^2*q*d^2) C L (1/W^1000) ≤
        10^30 * (W^6*H*J/d) := by
  have hJ := h.cut.Jp
  have hd := h.dp
  have hw := h.Wp
  apply (mul_le_mul_of_nonneg_left (add_le_add (h.grid_cost hlo hhi)
    (add_le_add (h.background (N := N)) (h.strip_cost hhi))) (Nat.cast_nonneg N)).trans
  calc
    _ ≤ 65*H * (10^7*(W^6*J/d) + (10^3*(W^6*J/d) + 10^19*(W^6*J/d))) := by gcongr
    _ = (65*(10^7 + (10^3 + 10^19))) * (W^6*H*J/d) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem total_cost (hN : N = 64*H+1) :
    weightedCost (bandParams W (d^4) J) N X H M A B R ℓ ℓ C L (d^4) d
      (64*W^2*J/d) (64*W^2*q*d^2) (1/W^1000) ≤ 10^40 * (W^6*H*J/d) := by
  obtain ⟨hlo,hhi⟩ := h.cut.group_size hN
  have hJ := h.cut.Jp
  have hd := h.dp
  have hw := h.Wp
  have he : H*J/d ≤ W^6*H*J/d := by
    have hh : (H:ℝ) ≤ W^6*H := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.W1)
    gcongr
  unfold weightedCost
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (h.cells_cost.trans he) (h.slab.trans he)) (h.hyper_cost hlo hhi))
    (by norm_num : (0:ℝ) ≤ 4)) (h.shift.trans he)).trans
  have : 0 ≤ W^6*H*J/d := by positivity
  linarith only [this]

theorem fourth_cost (hN : N = 64*H+1) :
    72 * C^4 * X * H * weightedCost (bandParams W (d^4) J) N X H M A B R ℓ ℓ C L (d^4) d
      (64*W^2*J/d) (64*W^2*q*d^2) (1/W^1000) ≤ ((H:ℝ)/W^2)^4 := by
  have hJ := h.cut.Jp
  have hd := h.dp
  have hw := h.Wp
  have hc := h.Cp
  have hx := h.cut.xp
  have hy := h.cut.yp
  apply (mul_le_mul_of_nonneg_left (h.total_cost hN)
    (show 0 ≤ 72*C^4*X*H by positivity)).trans
  calc
    _ ≤ 72*W^4*X*H*(10^40*(W^6*H*J/d)) := by have := h.CW; gcongr
    _ = (72*10^40 / W^7)*((H:ℝ)/W^2)^4 := by
      rw [h.de,h.cut.Jy,← h.cut.qx]
      have := h.cut.qpos
      field_simp
    _ ≤ _ := by
      apply mul_le_of_le_one_left (by positivity)
      rw [div_le_one (by positivity)]
      exact (show 72*10^40 ≤ W by linarith only [h.large]).trans
        (le_self_pow₀ h.W1 (by norm_num))

end Erdos470.Elementary.WeightScale
end
end

/- ## WeightedEstimate -/
section
/-
# Weighted Type II cancellation from finitely many rational chirp tests

For every fixed error tolerance the normalized estimate costs one
logarithm for the dyadic subdivision. Removing the normalizations
from both coefficients gives the rough-number bound εH/log X.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

theorem weighted_estimate {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) : WeightedEstimate C ε := by
  let W := max ((10:ℝ)^60) (max (C+1) (10/ε))
  have hw : 10^60 ≤ W := le_max_left _ _
  have hc : C+1 ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have htol : 10/ε ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  have hw1 : 1 ≤ W := by linarith only [hw]
  have hp := zero_lt_one.trans_le hw1
  let T := ⌈W^2000⌉₊
  have ht : W^2000 ≤ T := Nat.le_ceil _
  have ht1 : 1 ≤ T := by exact_mod_cast (one_le_pow₀ hw1).trans ht
  refine ⟨T,ht1,?_⟩
  intro X H U R c g L hr hmaj hg hl waves
  have hx : 1 < (X:ℝ) := by exact_mod_cast (by have := hr.x; omega : 1 < X)
  have hel : 10 * ((H:ℝ)/W^2) * Real.log X ≤ ε*H*Real.log X := by
    apply mul_le_mul_of_nonneg_right _ (Real.log_pos hx).le
    have he : 10 ≤ ε*W^2 := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp (htol.trans (le_self_pow₀ hw1 (by norm_num)))
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg H)).trans_eq (by ring)
  apply WeightedBilinear.mono _ hel
  apply weighted_of_blocks_log hr.x hg.sep.le (by positivity)
  intro M hM hs a b ha hb
  let N := 64*H+1
  have : NeZero N := ⟨by unfold N; omega⟩
  obtain ⟨A,B,ℓ,s⟩ := make_weight_scale hr hw ht hC hc hg.diff_nonneg hl hM hs
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
  exact (weighted_block hC hmaj hg waves (s.ready (N := N) rfl) ha hb).trans
    (s.fourth_cost (N := N) rfl)

theorem rough_estimate {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) : RoughEstimate C ε :=
  (weighted_estimate hC hε).rough

end Erdos470.Elementary
end
end

/- ## SmallBilinear -/
section
/-
# Small-factor multilinear cancellation

Use the positive sieve majorant at level X^(e/2000) to get the
rough bilinear bound with accuracy e. The first-crossing decomposition
then gives a normalized error at most multiplier K δ times e. Both
the width e and the list of required rational waves are fixed before X.
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open PrimeReduction.Lattice Erdos470.Elementary.Transfer.Small

theorem small_bilinear : SmallBilinear := by
  intro δ ε K hδ hδ' hnum hε
  have hK : 1 ≤ K := by
    by_contra! h
    simp [show K = 0 by omega] at hnum
  let e := min 0.001 (ε / multiplier K δ)
  have hm := multiplier_pos hK δ
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 0.001 := min_le_left _ _
  have hc : multiplier K δ * e ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hm).mp (min_le_right _ _)
  obtain ⟨C,hC,hmajor⟩ := hasMajorant hδ (by positivity : 0 < e/2000)
  let D := max C (10^8)
  have hcd : C ≤ D := le_max_left _ _
  have hd : 10^8 ≤ D := le_max_right _ _
  have hd' : 192 ≤ D := le_trans (by norm_num) hd
  obtain ⟨T,hT,hr⟩ := rough_estimate (hC.trans hcd) he
  refine ⟨e,T,he,he',hT,?_⟩
  filter_upwards [hmajor,ev_range he T,ev_bounds he he' hδ hδ' hK hnum]
    with X hmaj hrange hbounds
  intro H g L hH hwin hL hw k hk
  obtain ⟨c,hc',hdom⟩ := hmaj
  have hmaj' : Majorant ⌊(X:ℝ)^(e/2000)⌋₊ c D :=
    ⟨hc'.nonneg,hc'.mass,hc'.mean.trans hcd,hc'.fourth.trans hcd⟩
  have hwin' : Window X (3*H) g D L :=
    ⟨hwin.sep,hwin.nonneg.trans hd',hwin.diff_nonneg,hwin.support,
      fun n => (hwin.size n).trans hd',hwin.step⟩
  have hL' : L ≤ D*((3*H:ℕ):ℝ)/X := by
    apply hL.trans
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul hd (Nat.cast_le.mpr (by omega)) (by positivity)
      (zero_le_one.trans (hC.trans hcd))
  have hR := hrange H hH
  have hb := hr hR hmaj' hdom hwin' hL' hw
  exact ((hbounds H hH hR.sep).finite he hwin hb hk).trans hc

end Erdos470.Elementary.Transfer
end
end

open Filter Finset Real Erdos470.Elementary.Transfer

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2.H2]
  intro δ ε K hδ hd hk he
  obtain ⟨e,T,hp,hu,hT,hx⟩ := small_bilinear hδ hd hk he
  refine ⟨e,T,hp,hu,hT,?_⟩
  filter_upwards [hx] with X hX
  intro H g L hl hr hs hn hsup hg hstep hL hw
  exact hX H g L ⟨hl,hr⟩ ⟨hs,by norm_num,hn,hsup,hg,hstep⟩ hL hw
