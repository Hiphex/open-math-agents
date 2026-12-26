import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2_H1_R1

/-!
# Transferring cancellation to primes
-/

/- ## Cyclic -/
section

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

def hat (f : ZMod N → ℂ) (k : ZMod N) : ℂ := (N:ℂ)⁻¹ * ZMod.dft f k

theorem hat_apply (f : ZMod N → ℂ) (k : ZMod N) :
    hat f k = (N:ℂ)⁻¹ * ∑ t : ZMod N, ZMod.stdAddChar (-(t*k)) * f t := rfl

end PrimeReduction.Cyclic
end
end

/- ## UpperSieve -/
section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section
namespace UpperSieve

def G (z : ℕ) : ℝ := ∑ q ∈ Icc 1 z with Squarefree q, (q : ℝ)⁻¹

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

private lemma gcd_sum {z d e : ℕ} (hd : d ∈ Icc 1 z) :
    (d.gcd e : ℝ) = ∑ h ∈ Icc 1 z, if h ∣ d ∧ h ∣ e then (h.totient : ℝ) else 0 := by
  obtain ⟨hp,hle⟩ := mem_Icc.mp hd
  have hg : d.gcd e ∈ Icc 1 z := mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_left e hp, (Nat.gcd_le_left e hp).trans hle⟩
  simp only [← Nat.dvd_gcd_iff]
  rw [← sum_filter, filter_dvd hg, ← Nat.cast_sum, Nat.sum_totient]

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

theorem sifted_mul_G (x T : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    ((sifted x T z).card : ℝ) * G z ≤ T + (z : ℝ)^4 / G z := by
  have hp : 0 < G z := lt_of_lt_of_le zero_lt_one (one_le_G hz)
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', mul_assoc, ← pow_two]
  exact sifted_mul_G_sq x T hz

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

theorem divisor_bound (hδ : 0 < δ) (b : ℝ) :
    ∃ C : ℕ, ∀ X : ℕ, 2 ≤ X → ∀ n : ℕ,
    (n:ℝ) ≤ (X:ℝ)^b → Rough ⌊(X:ℝ)^δ⌋₊ n → n.divisors.card ≤ C := by
  obtain ⟨k,hk⟩ := exists_nat_gt (b/δ)
  refine ⟨2^k,fun X hX n hn h => h.card_bound k ?_⟩
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hkk := (div_lt_iff₀ hδ).mp hk
  have h0 := rpow_lt_rpow_of_exponent_lt hx hkk
  rw [mul_comm (k:ℝ),Real.rpow_mul_natCast (by positivity)] at h0
  have h1 := pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one ((X:ℝ)^δ)).le k
  exact_mod_cast hn.trans_lt (h0.trans_le h1)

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

lemma choice_large (h : n ∈ choices z N) : z < n := by
  have ht : term z n ≠ 0 := by
    obtain ⟨hn,_,hr⟩ := mem_choices.mp h
    rw [term_apply,if_pos hn]
    simp [rho,hr]
  exact lt_of_not_ge (fun h' => ht (term_small (by omega)))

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

def broad (X : ℕ) (B : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Ioc X ⌊exp B * (X:ℝ)⌋₊ then 1/(n:ℂ) else 0

def compareTest (X H u v : ℕ) (B : ℝ) (n : ℕ) : ℂ :=
  short X H u v 0 0 n - (((v:ℝ)-u)/((H:ℝ)*B) : ℝ) * broad X B n

structure LocalRange (X H u v : ℕ) (e : ℝ) : Prop where
  lower : (X:ℝ)^(0.665:ℝ) ≤ H
  upper : (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e)
  left : X-4*H ≤ u
  order : u ≤ v
  right : v ≤ X+4*H

def smallFactors (X : ℕ) (δ : ℝ) (k : ℕ) (F : ℕ → ℂ) :=
  log (X:ℝ) * ‖multilinear ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.4:ℝ)⌋₊ (k+1) F‖

def SmallComparison : Prop :=
  ∀ {δ e B ε : ℝ} {K k : ℕ}, 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → k < K →
    0 < e → e ≤ 0.001 → 1 ≤ B → 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, LocalRange X H u v e →
      smallFactors X δ k (compareTest X H u v B) ≤ ε

def SmallOscillation : Prop :=
  ∀ {δ e T ε : ℝ} {K k : ℕ}, 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → k < K →
    0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → ∃ A : ℝ, 1 ≤ A ∧
    ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v e →
      |β| ≤ T * H / X → (p ≠ 0 ∨ A ≤ |β| * H) →
      smallFactors X δ k (short X H u v ((p:ℝ)/q) β) ≤ ε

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

structure Spaced (X : ℕ) (s : ℝ) (f : ℕ → ℝ) : Prop where
  low : ∀ q ∈ Icc 1 (upto X), f q * s^331 ≤ q
  ratio : ∀ q r : ℕ, q ≤ r → f q * r ≤ f r * q

def closeAt (X : ℕ) (s : ℝ) (f : ℕ → ℝ) (m : ℕ) :=
  (Icc 1 (upto X)).filter (fun q => |f q - m| ≤ 1/s^34)

def indices (s : ℝ) := Icc 1 ⌊s^290⌋₊

def near (X : ℕ) (s : ℝ) (f : ℕ → ℝ) :=
  (indices s).biUnion (closeAt X s f)

lemma Grid.step (g : Grid X s) {n : ℕ} (hn : 1 ≤ n) : 10000 ≤ s^n :=
  g.large.trans (le_self_pow₀ g.one (by omega))

lemma Grid.tolerance (g : Grid X s) : 1/s^34 ≤ 1/2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [g.step (by decide : 1 ≤ 34)]

lemma Spaced.idx (h : Spaced X s f) (g : Grid X s) (hm : 1 ≤ m)
    (hq : q ∈ closeAt X s f m) : m ∈ indices s ∧ s^330 ≤ (q:ℝ) := by
  have hs := g.pos
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he.trans g.tolerance)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh := h.low _ hq
  have hl : (1/2:ℝ) ≤ f q := by linarith
  have hu : f q ≤ s^289 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<s^331)
    rw [← pow_add]
    exact hh.trans ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans g.level)
  constructor
  · have hu' : (m:ℝ) ≤ s^290 := by
      rw [pow_succ]
      nlinarith only [h₁,hu,g.step (by decide : 1 ≤ 289),g.large]
    exact mem_Icc.mpr ⟨hm,Nat.le_floor hu'⟩
  · apply le_trans _ hh
    rw [pow_succ s 330]
    have he' : 1 ≤ f q * s := by nlinarith only [hl,g.large]
    exact (show s^330 = 1*s^330 by ring).trans_le
      ((mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ s^330)).trans_eq (by ring))

lemma close_spread {l r m t : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hm : 1 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (h₁ : m-t ≤ a) (h₂ : b ≤ m+t) (h : a*r ≤ b*l) :
    (r-l)*m ≤ 4*t*l := by
  have h₃ := (mul_le_mul_of_nonneg_right h₁ hr).trans (h.trans
    (mul_le_mul_of_nonneg_right h₂ hl))
  by_cases hh : r ≤ l
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh)
      (by linarith : 0 ≤ m)).trans (by positivity)
  have h₄ : r ≤ 3*l := by
    linarith only [h₃,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (le_of_not_ge hh)),
      mul_le_mul_of_nonneg_right ht' (add_nonneg hl hr)]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ ht]

lemma Spaced.weight (h : Spaced X s f) (g : Grid X s) (hm : 1 ≤ m) :
    (∑ q ∈ closeAt X s f m, (q:ℝ)⁻¹) ≤ 1/s^330 + (4/s^34)*(m:ℝ)⁻¹ := by
  let S := closeAt X s f m
  change (∑ q ∈ S, (q:ℝ)⁻¹) ≤ _
  have hs := g.pos
  by_cases hh : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hh,sum_empty]
    positivity
  let l := S.min' hh
  let r := S.max' hh
  have hl : l ∈ S := min'_mem _ _
  have hr : r ∈ S := max'_mem _ _
  have hl₀ := (mem_Icc.mp (mem_filter.mp hl).1).1
  have hmin : s^330 ≤ (l:ℝ) := (h.idx g hm hl).2
  have h₀ : l ≤ r := le_max' _ _ hl
  have hu : S ⊆ Icc l r :=
    fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have hc : (S.card:ℝ) ≤ r+1-(l:ℝ) := by
    have hu' := card_le_card hu
    rw [Nat.card_Icc] at hu'
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : S.card+l ≤ r+1)
  have h₁ := (abs_le.mp (mem_filter.mp hl).2).1
  have h₂ := (abs_le.mp (mem_filter.mp hr).2).2
  have hw := close_spread (Nat.cast_nonneg (α:=ℝ) l) (Nat.cast_nonneg r)
    (by exact_mod_cast hm : (1:ℝ) ≤ m) (by positivity) g.tolerance
    (by linarith only [h₁] : (m:ℝ) - 1/s^34 ≤ f l)
    (by linarith only [h₂] : f r ≤ m + 1/s^34) (h.ratio l r h₀)
  have hq : ((r:ℝ)-l)/l ≤ (4/s^34)*(m:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [← mul_div_assoc,mul_one] using hw
  have he : (∑ q ∈ S, (q:ℝ)⁻¹) ≤ ∑ _ ∈ S, (l:ℝ)⁻¹ := by
    refine sum_le_sum ?_
    intro q hq'
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity : (0:ℝ)<l) (Nat.cast_le.mpr (mem_Icc.mp (hu hq')).1)
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv] at he
  apply (he.trans (div_le_div_of_nonneg_right hc (by positivity))).trans
  rw [show (r:ℝ)+1-l = 1+(r-l:ℝ) by ring,add_div]
  exact add_le_add (one_div_le_one_div_of_le (by positivity) hmin) hq

lemma reciprocal_union {ι : Type} (S : Finset ι) (U : ι → Finset ℕ) :
    (∑ q ∈ S.biUnion U, (q:ℝ)⁻¹) ≤ ∑ i ∈ S, ∑ q ∈ U i, (q:ℝ)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have he := sum_union_inter (s₁:=U i) (s₂:=S.biUnion U) (f:=fun q : ℕ => (q:ℝ)⁻¹)
    have hh : 0 ≤ ∑ q ∈ U i ∩ S.biUnion U, (q:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
    linarith only [ih,he,hh]

lemma Spaced.near_sum (h : Spaced X s f) (g : Grid X s) :
    (∑ q ∈ near X s f, (q:ℝ)⁻¹) ≤ 1/s^32 := by
  have hs := g.pos
  have hc : ((indices s).card:ℝ) ≤ s^290 := by
    simp only [indices,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hr : (∑ m ∈ indices s, (m:ℝ)⁻¹) ≤ s := by
    apply g.harmonic
    rw [← g.full]
    exact (Nat.floor_le (by positivity)).trans (pow_le_pow_right₀ g.one (by decide))
  apply (reciprocal_union (indices s) (closeAt X s f)).trans
  apply (sum_le_sum (s:=indices s) (fun m hm => h.weight g (mem_Icc.mp hm).1)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/s^330))
    (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4/s^34))).trans
  have hu := pow_le_pow_right₀ g.one (by decide : 33 ≤ 40)
  calc
    _ = 1/s^40 + 4/s^33 := by field_simp
    _ ≤ 1/s^33 + 4/s^33 := add_le_add_left (one_div_le_one_div_of_le (by positivity) hu) _
    _ ≤ _ := by
      field_simp
      linarith only [g.large]

lemma Spaced.bad (h : Spaced X s f) (g : Grid X s) (hq : q ∈ Icc 1 (upto X))
    (hm : 1 ≤ m) (hm' : |f q - m| ≤ 1/s^34) : q ∈ near X s f := by
  have hh : q ∈ closeAt X s f m := mem_filter.mpr ⟨hq,hm'⟩
  exact mem_biUnion.mpr ⟨m,(h.idx g hm hh).1,hh⟩

end Transfer
end Erdos470.Elementary
end
end

/- ## ProdDefs -/
section

open Filter Real Finset PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

def gridScale (X : ℕ) (δ : ℝ) : ℝ := (10 / δ) * log (X : ℝ)
def gridRadius (X : ℕ) (δ : ℝ) : ℕ :=
  ⌊gridScale X δ * (X : ℝ) ^ (0.34 : ℝ) / 3⌋₊
def prodGrid (X : ℕ) (δ : ℝ) : Finset ℤ :=
  Icc (-(gridRadius X δ : ℤ)) (gridRadius X δ : ℤ)
def gridArg (X : ℕ) (δ θ : ℝ) (j : ℤ) : ℝ := θ + (j : ℝ) / gridScale X δ

def gridPoly (X : ℕ) (δ a b : ℝ) (ξ : ℕ → ℂ) (θ : ℝ) (j : ℤ) : ℂ :=
  harmonic X ⌊(X : ℝ) ^ δ⌋₊ a b ξ (gridArg X δ θ j)

def prodKernel (X : ℕ) (b c v : ℝ) : ℂ :=
  ∑ n ∈ band X b c, phase (v * log (n : ℝ)) / n

def HasProdKernel (b c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ v : ℝ, |v| ≤ (X : ℝ) ^ (0.34 : ℝ) →
    ‖prodKernel X b c v‖ ≤
      C * (log (X : ℝ) / (1 + |v|) + Real.sqrt |v| / (X : ℝ) ^ b)

def HasProdLarge (δ a b : ℝ) (ξ : ℕ → ℂ) : Prop :=
  ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    (∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
      ∑ j ∈ prodGrid X δ with (X:ℝ)^(-κ) ≤ ‖gridPoly X δ a b ξ θ j‖,
        ‖gridPoly X δ a b ξ θ j‖^3 ≤ C) ∧
    (∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
      ∑ j ∈ prodGrid X δ with (X:ℝ)^(-κ) ≤ ‖gridPoly X δ a b ξ θ j‖ ∧
        t ≤ |gridArg X δ θ j|, ‖gridPoly X δ a b ξ θ j‖^3 ≤ ε)

def HasProdMean {k : ℕ} (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
    ∑ j ∈ prodGrid X δ, ∏ i, ‖gridPoly X δ (a i) (b i) (ξ i) θ j‖ ≤ C) ∧
  (∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
    ∑ j ∈ prodGrid X δ with t ≤ |gridArg X δ θ j|,
      ∏ i, ‖gridPoly X δ (a i) (b i) (ξ i) θ j‖ ≤ ε)

end Erdos470.Elementary
end
end

/- ## Resonance -/
section

open Finset
noncomputable section
namespace PrimeReduction.Cyclic

theorem phase_int (m : ℤ) : phase m = 1 := by
  rw [phase, Complex.ofReal_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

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

/- ## ShortGap -/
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

variable {m r : ℕ} {f : ℕ → ℝ} {x : ℝ}

lemma Spaced.gap (h : Spaced X s f) (g : Grid X s) (hq : q ∈ Icc 1 (upto X))
    (he : q ∉ near X s f) (hx : |x| = f q)
    (h₁ : δ ≤ f q) (h₂ : δ ≤ 1/s^34) :
    δ ≤ |x - (round x:ℝ)| := by
  by_cases hm : round x = 0
  · simpa [hm,hx] using (h₁.trans_eq hx.symm : δ ≤ |x|)
  have hp : 1 ≤ (round x).natAbs := Nat.pos_of_ne_zero (mt Int.natAbs_eq_zero.mp hm)
  have hc : ((round x).natAbs:ℝ) = |(round x:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  by_contra! h'
  apply he
  apply h.bad g hq hp
  rw [hc,← hx]
  exact (abs_abs_sub_abs_le_abs_sub x (round x:ℝ)).trans (h'.le.trans h₂)

lemma unit_amp (t : Finset ℕ) : Amp t (fun _ => 1) 1 0 := by
  constructor <;> intros <;> simp

lemma progression_arc (a b : ℕ) (φ : ℕ → ℝ) (hx : ∀ i, inc φ i = x)
    (hδ : 0 < δ) (h : δ ≤ |x - (round x:ℝ)|) :
    ‖∑ i ∈ Ico a b, phase (φ i)‖ ≤ 4/δ := by
  have he : ∀ i, derivativeResidue φ (round x) i = x - (round x:ℝ) := fun i => by rw [derivativeResidue,hx]
  have hr : Arc (Ico a b) (derivativeResidue φ (round x)) δ := by
    constructor
    · intro i _
      rw [he]
      exact ⟨h,abs_sub_round x⟩
    · intro i _ j _
      rw [he,he,← sq]
      exact sq_pos_of_ne_zero (abs_pos.mp (hδ.trans_le h))
    · intro i _ j _ _
      rw [he,he]
  simpa using arc_bound hδ (by norm_num) le_rfl (unit_amp _) hr

def lineStep (β : ℝ) (q : ℕ) := |β| * q
def quadStep (X : ℕ) (c : ℝ) (h q : ℕ) := |c| * h * (q:ℝ)^2 / X
def shifts (s : ℝ) := Ico 1 ⌊s^14⌋₊
def closeShift (X : ℕ) (s c : ℝ) :=
  (shifts s).biUnion fun h => near X s (quadStep X c h)

lemma Grid.spaced_line (g : Grid X s) (hH : (H:ℝ) ≤ s^667)
    (ht : T ≤ s) (hb : |β| ≤ T*H/X) : Spaced X s (lineStep β) := by
  have hs := g.pos
  have hx := g.base
  have hh : |β| * s^331 ≤ 1 := by
    have he : |β| * X ≤ s * s^667 :=
      ((le_div_iff₀ (by positivity)).mp hb).trans
        ((mul_le_mul_of_nonneg_right ht (by positivity)).trans
          (mul_le_mul_of_nonneg_left hH hs.le))
    rw [← g.full] at he
    have ha : s*s^667 ≤ s^669 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ g.one (by decide)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < s^669)
    rw [mul_assoc,← pow_add,one_mul]
    exact he.trans ha
  constructor
  · intro q _
    unfold lineStep
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (by positivity) hh
  · intro q r _
    exact le_of_eq (by unfold lineStep; ring)

lemma Grid.q_le (g : Grid X s) (hq : q ∈ Icc 1 (upto X)) : (q:ℝ) ≤ s^620 :=
  (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans g.level

lemma Grid.spaced_quad (g : Grid X s) (hc : |c| ≤ s)
    {h : ℕ} (hh : h ∈ shifts s) : Spaced X s (quadStep X c h) := by
  have hs := g.pos
  have hx := g.base
  have hu : (h:ℝ) ≤ s^14 := (Nat.cast_le.mpr (mem_Ico.mp hh).2.le).trans (Nat.floor_le (by positivity))
  constructor
  · intro q hq
    have he : |c| * h * q * s^331 ≤ (X:ℝ) := by
      rw [← g.full]
      apply le_trans _ (pow_le_pow_right₀ g.one (by decide : 966 ≤ 1000))
      have he : s*s^14*s^620*s^331 = s^966 := by ring
      rw [← he]
      gcongr
      exact g.q_le hq
    rw [quadStep,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) q)]
  · intro q r hqr
    unfold quadStep
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqr)
      (by positivity : 0 ≤ |c| * h * q * r)]

lemma Grid.close_sum (g : Grid X s) (hc : |c| ≤ s) :
    (∑ q ∈ closeShift X s c, (q:ℝ)⁻¹) ≤ 1/s^18 := by
  have hs := g.pos
  have ht : ((shifts s).card:ℝ) ≤ s^14 := by
    rw [shifts,Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  apply (reciprocal_union (shifts s) (fun h => near X s (quadStep X c h))).trans
  apply (sum_le_sum (s:=shifts s) (fun h hh => (g.spaced_quad hc hh).near_sum g)).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1/s^32)).trans_eq (by field_simp)

lemma Grid.shift_upper (g : Grid X s) (hl : s^665 ≤ H) (hq : q ∈ Icc 1 (upto X)) :
    s^45 ≤ (H:ℝ)/q := by
  have hs := g.pos
  have hp := (mem_Icc.mp hq).1
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (g.q_le hq) (by positivity : 0 ≤ s^45)).trans
    (by rw [← pow_add]; exact hl)

lemma Grid.linear_sum (g : Grid X s) (hl : s^665 ≤ H) (hh : (H:ℝ) ≤ s^667)
    (ht : T ≤ s) (hb : |β| ≤ T*H/X) (hb' : s^10 ≤ |β| * H)
    (hq : q ∈ Icc 1 (upto X)) (he : q ∉ near X s (lineStep β))
    (a b : ℕ) (φ : ℕ → ℝ) (hx : ∀ i, inc φ i = β*q) :
    ‖∑ i ∈ Ico a b, phase (φ i)‖ ≤ ((H:ℝ)/q)/s^5 := by
  have hs := g.pos
  have hp := (mem_Icc.mp hq).1
  have hH := lt_of_lt_of_le (by positivity : 0 < s^665) hl
  have h₁ : s^10 / ((H:ℝ)/q) ≤ lineStep β q := by
    rw [lineStep,div_div_eq_mul_div,div_le_iff₀ hH,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have h₂ : s^10 / ((H:ℝ)/q) ≤ 1/s^34 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
    exact (pow_le_pow_right₀ g.one (by decide : 10+34 ≤ 45)).trans (g.shift_upper hl hq)
  have hg := (g.spaced_line hh ht hb).gap g hq he
    (show |β*q| = lineStep β q by simp [lineStep,abs_mul]) h₁ h₂
  apply (progression_arc a b φ hx (by positivity) hg).trans
  have h₃ := g.step (by decide : 1 ≤ 5)
  field_simp
  linarith only [h₃]

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortQuad -/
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

variable {A B : ℕ} {P D : ℝ} {φ : ℕ → ℝ}

def chirp (X q : ℕ) (c β : ℝ) (i : ℕ) :=
  c*((q:ℝ)*i-X)^2/(2*X) + β*((q:ℝ)*i-X)

lemma chirp_increment (X q : ℕ) (c β : ℝ) (i j : ℕ) :
    inc (chirp X q c β) j = inc (chirp X q c β) i +
      c*(q:ℝ)^2/X*((j:ℝ)-i) := by
  unfold chirp inc
  push_cast
  ring

lemma chirp_linear (X q : ℕ) (β : ℝ) (i : ℕ) :
    inc (chirp X q 0 β) i = β*q := by
  unfold chirp inc
  push_cast
  ring

lemma chirp_shift (X q h : ℕ) (c β : ℝ) (i : ℕ) :
    inc (fun j => chirp X q c β (j+h) - chirp X q c β j) i =
      c*h*(q:ℝ)^2/X := by
  unfold chirp inc
  push_cast
  ring

lemma chirp_neg (X q A B : ℕ) (c β : ℝ) :
    ‖∑ i ∈ Ico A B, phase (chirp X q (-c) (-β) i)‖ =
      ‖∑ i ∈ Ico A B, phase (chirp X q c β i)‖ := by
  have he (i : ℕ) : chirp X q (-c) (-β) i = -(chirp X q c β i) := by unfold chirp; ring
  simp only [he,phase_neg,← map_sum,Complex.norm_conj]

lemma chirp_rise (X q : ℕ) (c β : ℝ) (hc : 0 ≤ c)
    (hp : ((Ico A B).card:ℝ) ≤ 9*P) :
    Rise (Ico A B) (inc (chirp X q c β)) (c*(q:ℝ)^2/X) (c*(q:ℝ)^2/X*(9*P)) := by
  constructor
  · intro i _ j _ hij
    rw [chirp_increment X q c β i j]
    exact add_le_add_right (le_mul_of_one_le_right (by positivity)
      (by rw [le_sub_iff_add_le,add_comm]; exact_mod_cast hij)) _
  · intro i hi j hj hij
    rw [chirp_increment X q c β i j]
    rw [Nat.card_Ico] at hp
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ hp
    rw [sub_le_iff_le_add]
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    exact_mod_cast (by omega : j ≤ B-A+i)

lemma Grid.second_calc (g : Grid X s) (hD : 0 < D) (hP : 0 < P)
    (hu : D*s^8 ≤ 1) (hd : s^8 ≤ D*P) :
    (2 + D^2*(9*P))*(11/D) ≤ P/s^5 := by
  have hs := g.pos
  have h₁ : 22/D ≤ 22*(P/s^8) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hD (by positivity)]
    linarith only [hd]
  have h₂ : 99*D*P ≤ 99*(P/s^8) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu hP.le]
  have h₃ : (2+D^2*(9*P))*(11/D) = 22/D+99*D*P := by field_simp; ring
  rw [h₃]
  apply (add_le_add h₁ h₂).trans
  rw [← add_mul]
  field_simp
  linarith only [g.step (by decide : 1 ≤ 3)]

lemma Grid.second_low (g : Grid X s) (hl : s^665 ≤ H) (hc : 1 ≤ c*s)
    (hq : q ∈ Icc 1 (upto X)) :
    s^8 ≤ √(c*(q:ℝ)^2/X)*((H:ℝ)/q) := by
  have hs := g.pos
  have hx := g.base
  have hp := (mem_Icc.mp hq).1
  have hc' : 0 < c := pos_of_mul_pos_left (zero_lt_one.trans_le hc) hs.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),div_pow]
  have he : c*(q:ℝ)^2/X * ((H:ℝ)^2/(q:ℝ)^2) = c*(H:ℝ)^2/X := by field_simp
  rw [he,le_div_iff₀ (by positivity),← g.full,← pow_mul,← pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hl 2) hc'.le)
  rw [← pow_mul,show 665*2 = 1+1329 by decide,pow_add s 1 1329,pow_one,← mul_assoc]
  exact (pow_le_pow_right₀ g.one (by decide : 8*2+1000 ≤ 1329)).trans
    (le_mul_of_one_le_left (by positivity) hc)

lemma Grid.second_chirp_pos (g : Grid X s) (hl : s^665 ≤ H) (hc : 1 ≤ c*s)
    (hq : q ∈ Icc 1 (upto X)) (hp : ((Ico A B).card:ℝ) ≤ 9*((H:ℝ)/q))
    (hu : c*(q:ℝ)^2/X*s^16 ≤ 1) (β : ℝ) :
    ‖∑ i ∈ Ico A B, phase (chirp X q c β i)‖ ≤ ((H:ℝ)/q)/s^5 := by
  let D := √(c*(q:ℝ)^2/X)
  let P := (H:ℝ)/q
  have hs := g.pos
  have hx := g.base
  have hq' := (mem_Icc.mp hq).1
  have hc' : 0 < c := pos_of_mul_pos_left (zero_lt_one.trans_le hc) hs.le
  have hD : 0 < D := by unfold D; positivity
  have hP : 0 < P := lt_of_lt_of_le (by positivity : 0 < s^45) (g.shift_upper hl hq)
  have he : D^2 = c*(q:ℝ)^2/X := Real.sq_sqrt (by positivity)
  have hu' : D*s^8 ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,he,← pow_mul,one_pow]
    exact hu
  have hd := (le_mul_of_one_le_right hD.le (one_le_pow₀ g.one (n:=8))).trans hu'
  have hr := chirp_rise X q c β hc'.le hp
  rw [← he] at hr
  have ha := second_simple hD hd (by positivity) (by norm_num) le_rfl (unit_amp _) hr hp
  simp only [one_mul,mul_one,mul_zero,zero_mul,add_zero] at ha
  exact ha.trans (g.second_calc hD hP hu' (g.second_low hl hc hq))

lemma Grid.second_chirp (g : Grid X s) (hl : s^665 ≤ H) (hc : 1 ≤ |c| * s)
    (hq : q ∈ Icc 1 (upto X)) (hp : ((Ico A B).card:ℝ) ≤ 9*((H:ℝ)/q))
    (hu : |c| * (q:ℝ)^2/X*s^16 ≤ 1) (β : ℝ) :
    ‖∑ i ∈ Ico A B, phase (chirp X q c β i)‖ ≤ ((H:ℝ)/q)/s^5 := by
  rcases le_total 0 c with hc'|hc'
  · rw [abs_of_nonneg hc'] at hc hu
    exact g.second_chirp_pos hl hc hq hp hu β
  · rw [abs_of_nonpos hc'] at hc hu
    rw [← chirp_neg]
    exact g.second_chirp_pos hl hc hq hp hu (-β)

lemma Grid.shift_calc (g : Grid X s) (hp : s^45 ≤ P) :
    4*(9*P)*(9*P/⌊s^14⌋₊ + 4/(1/s^34)) ≤ (P/s^5)^2 := by
  have hs := g.pos
  have hP := lt_of_lt_of_le (by positivity : 0 < s^45) hp
  have hh : s^11 ≤ (⌊s^14⌋₊:ℝ) := by
    have h₁ : s^11 + 1 ≤ s^14 := by
      rw [show 14 = 11+3 by decide,pow_add]
      nlinarith only [g.step (by decide : 1 ≤ 11),g.step (by decide : 1 ≤ 3)]
    linarith only [h₁,Nat.lt_floor_add_one (s^14)]
  have ha := div_le_div_of_nonneg_left (by positivity : 0 ≤ 9*P) (by positivity) hh
  have hb : 4/(1/s^34) ≤ 4*P/s^11 := by
    rw [div_div_eq_mul_div,div_one,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  apply (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity : 0 ≤ 4*(9*P))).trans
  rw [← add_div]
  field_simp
  linarith only [g.large]

lemma Grid.chirp_sum (g : Grid X s) (hl : s^665 ≤ H)
    (hc : 1 ≤ |c| * s) (hc' : |c| ≤ s)
    (hq : q ∈ Icc 1 (upto X)) (hp : ((Ico A B).card:ℝ) ≤ 9*((H:ℝ)/q))
    (hn : q ∉ closeShift X s c) (β : ℝ) :
    ‖∑ i ∈ Ico A B, phase (chirp X q c β i)‖ ≤ ((H:ℝ)/q)/s^5 := by
  by_cases he : |c| * (q:ℝ)^2/X*s^16 ≤ 1
  · exact g.second_chirp hl hc hq hp he β
  have hs := g.pos
  have hx := g.base
  have hlo := g.shift_upper hl hq
  have hK := Nat.floor_pos.mpr (one_le_pow₀ g.one (n:=14))
  have hK' : (⌊s^14⌋₊:ℝ) ≤ 9*((H:ℝ)/q) := by
    apply (Nat.floor_le (by positivity)).trans
    exact ((pow_le_pow_right₀ g.one (by decide : 14 ≤ 45)).trans hlo).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans _ (g.shift_calc hlo)
  apply shift_phase A B (chirp X q c β) hK hp hK' (by positivity)
  intro h hh
  have h₀ := (mem_Ico.mp hh).1
  have h₁ : 1/s^34 ≤ quadStep X c h q := by
    rw [quadStep]
    calc
      _ ≤ 1/s^16 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ g.one (by decide))
      _ ≤ |c| * (q:ℝ)^2/X := (div_le_iff₀ (by positivity)).mpr (not_le.mp he).le
      _ ≤ _ := by
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast h₀)
  have h₃ : q ∉ near X s (quadStep X c h) := fun h' =>
    hn (mem_biUnion.mpr ⟨h,hh,h'⟩)
  have ha : |c*h*(q:ℝ)^2/X| = quadStep X c h q := by simp [abs_mul,abs_div,quadStep]
  exact progression_arc _ _ _ (chirp_shift X q h c β) (by positivity)
    ((g.spaced_quad hc' hh).gap g hq h₃ ha h₁ le_rfl)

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

lemma Grid.upto_pos (g : Grid X s) : 1 ≤ upto X :=
  Nat.floor_pos.mpr (Real.one_le_rpow g.base.le (by norm_num))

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

lemma Grid.step_card (g : Grid X s) (h : LocalRange X H u v e)
    (hq : q ∈ Icc 1 (upto X)) : ((steps u v q).card:ℝ) ≤ 9*((H:ℝ)/q) := by
  have hd := (abs_le.mp (prog_diff h.order (mem_Icc.mp hq).1)).2
  rw [progSeg_card _ _ (mem_Icc.mp hq).1,h.card] at hd
  have hlo := g.shift_upper (g.low h) hq
  have hua := div_le_div_of_nonneg_right h.length (Nat.cast_nonneg (α:=ℝ) q)
  rw [mul_div_assoc] at hua
  linarith only [hd,hua,hlo,g.step (by decide : 1 ≤ 45)]

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortVariation -/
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

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def diffSum (q u v : ℕ) (f : ℕ → V) :=
  (∑ n ∈ progSeg u v q, f n) - (q:ℝ)⁻¹ • ∑ n ∈ Ioc u v, f n

def countDiff (q u v : ℕ) :=
  ((progSeg u v q).card:ℝ) - ((Ioc u v).card:ℝ)/q

lemma diff_step (q : ℕ) (hu : u ≤ v) (f : ℕ → V) :
    diffSum q u (v+1) f - countDiff q u (v+1) • f (v+1) =
      diffSum q u v f - countDiff q u v • f (v+1) := by
  let D := fun n => f n - f (v+1)
  have he (w : ℕ) : diffSum q u w f - countDiff q u w • f (v+1) = diffSum q u w D := by
    unfold diffSum countDiff D
    simp only [sum_sub_distrib,sum_const,sub_smul,smul_sub]
    rw [div_eq_inv_mul,mul_smul]
    simp only [Nat.cast_smul_eq_nsmul]
    abel
  rw [he,he]
  unfold diffSum progSeg
  have hz : D (v+1) = 0 := sub_self _
  simp only [sum_filter,sum_Ioc_succ_top hu,hz,ite_self,add_zero]

lemma diff_variation (hq : 1 ≤ q) (hu : u ≤ v) (f : ℕ → V) :
    ‖diffSum q u v f - countDiff q u v • f (v+1)‖ ≤
      ∑ n ∈ Ioc u v, ‖f (n+1)-f n‖ := by
  induction v,hu using Nat.le_induction with
  | base => simp [diffSum,countDiff,progSeg]
  | succ v hu ih =>
    rw [sum_Ioc_succ_top hu]
    have he := diff_step q hu f
    have he' : diffSum q u (v+1) f - countDiff q u (v+1) • f (v+1+1) =
        diffSum q u v f - countDiff q u v • f (v+1) +
        countDiff q u (v+1) • (f (v+1) - f (v+1+1)) := by
      rw [← he,smul_sub]
      abel
    rw [he']
    apply (norm_add_le _ _).trans
    apply add_le_add ih
    rw [norm_smul,Real.norm_eq_abs,norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) (prog_diff (by omega) hq)

lemma diff_bound (hq : 1 ≤ q) (hu : u ≤ v) (f : ℕ → V) :
    ‖diffSum q u v f‖ ≤ (∑ n ∈ Ioc u v, ‖f (n+1)-f n‖) + ‖f (v+1)‖ := by
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add (diff_variation hq hu f) ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (prog_diff hu hq)

lemma diff_mono (hq : 1 ≤ q) (hu : u ≤ v) {f : ℕ → ℝ}
    (h₀ : ∀ n, 0 ≤ f n) (hd : ∀ n ∈ Ioc u v, f (n+1) ≤ f n) :
    |diffSum q u v f| ≤ f (u+1) := by
  rw [← Real.norm_eq_abs]
  apply (diff_bound hq hu f).trans
  have he : (∑ n ∈ Ioc u v, ‖f (n+1) - f n‖) = f (u+1)-f (v+1) := by
    induction v,hu using Nat.le_induction with
    | base => simp
    | succ v hu ih =>
      have hd' := hd (v+1) (mem_Ioc.mpr ⟨by omega,le_rfl⟩)
      rw [sum_Ioc_succ_top hu,ih (fun n hn => hd n ((Ioc_subset_Ioc_right
        (Nat.le_succ v)) hn)),Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hd')]
      ring
  rw [he,Real.norm_eq_abs,abs_of_nonneg (h₀ _),sub_add_cancel]

lemma phase_gap (x y : ℝ) :
    ‖phase x - phase y‖ ≤ 8*|x-y| := by
  have he : phase x - phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul,← phase_add,sub_add_cancel,one_mul]
  rw [he,norm_mul,norm_phase,mul_one]
  exact (norm_phase_sub_one_le _).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _))

lemma short_step (X : ℕ) (β : ℝ) (n : ℕ) :
    ‖shortPhase X 0 β (n+1) - shortPhase X 0 β n‖ ≤ 8*|β| := by
  unfold shortPhase
  apply (phase_gap _ _).trans_eq
  simp only [Nat.cast_add,Nat.cast_one,zero_mul,zero_div,zero_add]
  congr 2
  ring

lemma diff_short (h : LocalRange X H u v e) (hq : 1 ≤ q) (β : ℝ) :
    ‖diffSum q u v (shortPhase X 0 β)‖ ≤ 64*|β| * H+1 := by
  refine (diff_bound hq h.order _).trans (add_le_add ?_ (by simp [shortPhase]))
  apply (sum_le_sum (s:=Ioc u v) (fun n _ => short_step X β n)).trans
  rw [sum_const,nsmul_eq_mul,h.card]
  exact (mul_le_mul_of_nonneg_right h.length (by positivity : 0 ≤ 8*|β|)).trans_eq (by ring)

lemma diff_harmonic (hq : 1 ≤ q) (hu : u ≤ v) :
    |diffSum q u v (fun n => 1/(n:ℝ))| ≤ 1/((u+1:ℕ):ℝ) := by
  apply diff_mono hq hu (fun _ => by positivity)
  intro n hn
  have hn' : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ n)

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

lemma short_total (hu : Ioc u v ⊆ sample X) (c β : ℝ) :
    total X (short X H u v c β) =
      (∑ n ∈ Ioc u v, shortPhase X c β n) / H := by
  unfold total short
  rw [local_sum hu,sum_div]

lemma short_progression (hu : Ioc u v ⊆ sample X) (c β : ℝ) (q : ℕ) :
    progression X (short X H u v c β) q =
      (∑ n ∈ progSeg u v q, shortPhase X c β n) / H := by
  unfold progression short
  rw [local_progression hu,sum_div]

lemma progression_steps (hu : Ioc u v ⊆ sample X) (c β : ℝ) (hq : 1 ≤ q) :
    ‖progression X (short X H u v c β) q‖ =
    ‖∑ i ∈ steps u v q, phase (chirp X q c β i)‖ / H := by
  rw [short_progression hu,map_seg _ hq,norm_div,Complex.norm_natCast]
  simp only [shortPhase,chirp,Nat.cast_mul]

lemma Grid.short_trivial (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (c β : ℝ) (hq : q ∈ Icc 1 (upto X)) :
    ‖progression X (short X H u v c β) q‖ ≤ 9*(q:ℝ)⁻¹ := by
  rw [progression_steps (g.include h he) _ _ (mem_Icc.mp hq).1,div_le_iff₀ (g.width h)]
  apply (norm_sum_le _ _).trans
  simp only [norm_phase,sum_const,nsmul_eq_mul,mul_one]
  exact (g.step_card h hq).trans_eq (by ring)

lemma Grid.short_loss (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (hq : 1 ≤ q) (β : ℝ) :
    loss X (short X H u v 0 β) q ≤ (64*|β| * H+1)/H := by
  have hx := g.include h he
  rw [loss,short_progression hx,short_total hx,div_right_comm _ (H:ℂ) (q:ℂ),← sub_div,norm_div,
    Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [diffSum,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_inv_mul]
    using diff_short h hq β

lemma Grid.linear_mass (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (hβ : β ≠ 0) (ht : |β| ≤ 1/2) :
    ‖total X (short X H u v 0 β)‖ ≤ 4/(|β| * H) := by
  have hp : progression X (short X H u v 0 β) 1 = total X (short X H u v 0 β) := by
    simp [progression,total]
  rw [← hp,progression_steps (g.include h he) _ _ le_rfl,← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hx : ∀ i, inc (chirp X 1 0 β) i = β := by simp [chirp_linear]
  have ha : Arc (steps u v 1) (derivativeResidue (chirp X 1 0 β) 0) |β| := by
    have he (i) : derivativeResidue (chirp X 1 0 β) 0 i = β := by simp [derivativeResidue,hx]
    constructor
    · intro i _
      rw [he]
      exact ⟨le_rfl,ht⟩
    · intro i _ j _
      rw [he,he,← sq]
      exact sq_pos_of_ne_zero hβ
    · intro i _ j _ _
      rw [he,he]
  unfold steps at ha ⊢
  simpa using arc_bound (abs_pos.mpr hβ) (by norm_num) le_rfl (unit_amp _) ha

lemma Grid.even_spread (g : Grid X s) (h : LocalRange X H u v e)
    (hf : ∀ q ∈ Icc 1 (upto X), loss X F q ≤ s^11/H) :
    spread X (upto X) F ≤ 1/s^2 := by
  have hs := g.pos
  have hH := g.width h
  unfold spread
  apply (sum_le_sum (s:=Icc 1 (upto X)) (fun q hq =>
    mul_le_mul (g.tau q hq) (hf q hq) (norm_nonneg _) hs.le)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  apply (mul_le_mul_of_nonneg_right g.level (by positivity : 0 ≤ s*(s^11/H))).trans
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hH (by positivity),one_mul]
  apply le_trans _ (g.low h)
  simp only [← pow_succ',← pow_add]
  exact pow_le_pow_right₀ g.one (by decide)

lemma Grid.slow_spread (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (hβ : |β| * H ≤ s^10) :
    spread X (upto X) (short X H u v 0 β) ≤ 1/s^2 := by
  apply g.even_spread h
  intro q hq
  apply (g.short_loss h he (mem_Icc.mp hq).1 β).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_succ s 10]
  nlinarith only [hβ,g.large,g.step (by decide : 1 ≤ 10)]

lemma Grid.fast_spread (g : Grid X s) {S : Finset ℕ}
    (hS : (∑ q ∈ S, (q:ℝ)⁻¹) ≤ 1/s^18)
    (ht : ∀ q ∈ Icc 1 (upto X), ‖progression X F q‖ ≤ 9*(q:ℝ)⁻¹)
    (hg : ∀ q ∈ Icc 1 (upto X), q ∉ S →
      ‖progression X F q‖ ≤ (q:ℝ)⁻¹/s^5) :
    ‖total X F‖ ≤ 1/s^5 ∧ spread X (upto X) F ≤ 1/s^2 := by
  have hs := g.pos
  have ha : 1 ∉ S := by
    intro h
    have hh := (single_le_sum (f:=fun i : ℕ => (i:ℝ)⁻¹)
      (fun i _ => by positivity) h).trans hS
    simp only [Nat.cast_one,inv_one,le_div_iff₀ (by positivity : 0 < s^18),one_mul] at hh
    linarith [g.step (by decide : 1 ≤ 18)]
  have hm : ‖total X F‖ ≤ 1/s^5 := by
    simpa [progression,total] using hg 1 (mem_Icc.mpr ⟨le_refl _,g.upto_pos⟩) ha
  refine ⟨hm,?_⟩
  have hp (q : ℕ) (hq : q ∈ Icc 1 (upto X)) :
      loss X F q ≤ (if q ∈ S then 9*(q:ℝ)⁻¹ else 0) + 2*((q:ℝ)⁻¹/s^5) := by
    apply (norm_sub_le _ _).trans
    rw [norm_div,Complex.norm_natCast]
    have h₁ : ‖total X F‖/(q:ℝ) ≤ (q:ℝ)⁻¹/s^5 :=
      (div_le_div_of_nonneg_right hm (by positivity)).trans_eq (by ring)
    split
    · exact (add_le_add (ht _ hq) h₁).trans
        (by nlinarith only [show 0 ≤ (q:ℝ)⁻¹/s^5 by positivity])
    · rename_i he
      exact (add_le_add (hg _ hq he) h₁).trans_eq (by ring)
  have h₁ : (∑ q ∈ Icc 1 (upto X) with q ∈ S, (q:ℝ)⁻¹) ≤ 1/s^18 :=
    (sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun i _ _ => by positivity)).trans hS
  have h₂ := g.harmonic (upto X)
    (by rw [← g.full]; exact g.level.trans (pow_le_pow_right₀ g.one (by decide)))
  unfold spread
  apply (sum_le_sum (s:=Icc 1 (upto X)) (fun q hq =>
    mul_le_mul (g.tau q hq) (hp q hq) (norm_nonneg _) hs.le)).trans
  rw [← mul_sum,sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,← sum_div]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 9))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ s^5))
      (by norm_num : (0:ℝ) ≤ 2))) hs.le).trans
  have h₃ := one_div_le_one_div_of_le (show 0 < s^4 by positivity)
    (pow_le_pow_right₀ g.one (by decide : 4 ≤ 18))
  apply (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ)≤9))
      (2*(s/s^5))) hs.le).trans
  rw [show s * (9 * (1/s^4)+2*(s/s^5)) = 11/s^3 by field_simp; ring]
  field_simp
  linarith only [g.large]

lemma Grid.fast_short (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (ht : T ≤ s) (hb : |β| ≤ T*H/X) (hc : |c| ≤ s)
    (hc' : c ≠ 0 → 1 ≤ |c| * s) (hh : c ≠ 0 ∨ s^10 ≤ |β| * H) :
    ‖total X (short X H u v c β)‖ ≤ 1/s^5 ∧
      spread X (upto X) (short X H u v c β) ≤ 1/s^2 := by
  have hs := g.pos
  have hw := g.width h
  have hs' := g.low h
  by_cases h₀ : c = 0
  · subst c
    have hh' := hh.resolve_left (not_not.mpr rfl)
    have hx := (g.spaced_line (g.high h he) ht hb).near_sum g
    have hu := hx.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ g.one (by decide : 18 ≤ 32)))
    apply g.fast_spread hu (fun _ => g.short_trivial h he 0 β)
    intro q hq ha
    rw [progression_steps (g.include h he) _ _ (mem_Icc.mp hq).1]
    unfold steps
    apply (div_le_div_of_nonneg_right (g.linear_sum hs' (g.high h he) ht hb hh' hq ha
      _ _ _ (chirp_linear X q β)) hw.le).trans_eq
    field_simp
  · apply g.fast_spread (g.close_sum hc) (fun _ => g.short_trivial h he c β)
    intro q hq ha
    rw [progression_steps (g.include h he) _ _ (mem_Icc.mp hq).1]
    apply (div_le_div_of_nonneg_right (g.chirp_sum hs' (hc' h₀) hc hq (g.step_card h hq) ha β)
      hw.le).trans_eq
    field_simp

lemma Grid.small_frequency (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (ht : T ≤ s) (hb : |β| ≤ T*H/X) : |β| ≤ 1/2 := by
  have hs := g.pos
  have hx := g.base
  have h₁ := ((le_div_iff₀ (by positivity)).mp hb).trans
    ((mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) H)).trans
      (mul_le_mul_of_nonneg_left (g.high h he) hs.le))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<X)
  apply h₁.trans
  rw [← g.full,← pow_succ',show 1000 = 332+668 by decide,pow_add s 332,← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by linarith only [g.step (by decide : 1 ≤ 332)])

lemma oscillatory (c T : ℝ) (he : 0 < e) (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v e →
      |β| ≤ T * H / X → (c ≠ 0 ∨ A ≤ |β| * H) →
      ‖total X (short X H u v c β)‖ ≤ η ∧
      spread X (upto X) (short X H u v c β) ≤ η/log (X:ℝ) := by
  let A := max 1 (4/η)
  refine ⟨A,le_max_left _ _,?_⟩
  have ev (B : ℝ) : ∀ᶠ X : ℕ in atTop, B ≤ ruler X :=
    ev_pow (by norm_num) B
  filter_upwards [ev_grid,ev T,ev |c|,ev (1/|c|),ev (1/η)] with X g ht hc hc' hs
  intro H u v β h hb hh
  have h₁ := g.pos
  have h₂ := g.one
  have hw := log_pos g.base
  have h₃ : 1/ruler X ≤ η := (div_le_iff₀ h₁).mpr (by rw [mul_comm]; exact (div_le_iff₀ hη).mp hs)
  have hr : 1/ruler X^2 ≤ η/log (X:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hw,one_mul,sq,← mul_assoc]
    exact g.logs.trans (le_mul_of_one_le_left h₁.le ((div_le_iff₀ h₁).mp h₃))
  by_cases hf : c ≠ 0 ∨ ruler X^10 ≤ |β| * H
  · have h₄ : c ≠ 0 → 1 ≤ |c| * ruler X :=
      fun hn => by rw [mul_comm]; exact (div_le_iff₀ (abs_pos.mpr hn)).mp hc'
    obtain ⟨ha,hb'⟩ := g.fast_short h he.le ht hb hc h₄ hf
    exact ⟨ha.trans ((one_div_le_one_div_of_le h₁ (le_self_pow₀ h₂ (by decide : 5 ≠ 0))).trans h₃),
      hb'.trans hr⟩
  push Not at hf
  obtain ⟨rfl,hf⟩ := hf
  have hh' := hh.resolve_left (not_not.mpr rfl)
  have hm : 4/η ≤ |β| * H := (le_max_right _ _).trans hh'
  have hp : 0 < |β| * H := lt_of_lt_of_le (by positivity) hm
  have hβ : β ≠ 0 := abs_pos.mp (pos_of_mul_pos_left hp (by positivity))
  refine ⟨(g.linear_mass h he.le hβ (g.small_frequency h he.le ht hb)).trans ?_,
    (g.slow_spread h he.le hf.le).trans hr⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ hη).mp hm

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

def TestComparison : Prop :=
  ∀ {e B ε : ℝ}, 0 < e → e ≤ 0.001 → 1 ≤ B → 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, LocalRange X H u v e →
      ‖against X (compareTest X H u v B)‖ ≤ ε

def TestOscillation : Prop :=
  ∀ {e T ε : ℝ}, 0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → ∃ A : ℝ, 1 ≤ A ∧
    ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v e →
      |β| ≤ T * H / X → (p ≠ 0 ∨ A ≤ |β| * H) →
      let f := short X H u v ((p:ℝ)/q) β
      ‖against X f - total X f‖ ≤ ε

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

lemma Envelope.sub (h : Envelope X C F G) (h' : Envelope X C' F' G')
    (hc : 0 ≤ C) (hc' : 0 ≤ C') :
    Envelope X (C+C') (fun n => F n - F' n) (fun n => G n + G' n) := by
  constructor
  · intro n
    exact (norm_sub_le _ _).trans (add_le_add (h.cover _) (h'.cover _))
  · intro n hn
    by_cases hm : G n = 0
    · obtain ⟨h₁,h₂⟩ := h'.bounds n (by simpa [hm] using hn)
      exact ⟨h₁.trans (by gcongr; linarith),h₂.trans (by gcongr; linarith)⟩
    · obtain ⟨h₁,h₂⟩ := h.bounds n hm
      exact ⟨h₁.trans (by gcongr; linarith),h₂.trans (by gcongr; linarith)⟩
  · intro n
    rw [add_div]
    exact add_le_add (h.size n) (h'.size n)
  · rw [sum_add_distrib]
    exact add_le_add h.mass h'.mass
  · intro q hq
    rw [sum_add_distrib,sum_add_distrib,add_div,add_div,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h.exact_count q hq) (h'.exact_count q hq))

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

lemma Grid.short_envelope (g : Grid X s) (h : LocalRange X H u v e)
    (he : 0 ≤ e) (c β : ℝ) :
    Envelope X 8 (short X H u v c β) (constantOn u v (1/H)) := by
  have hw := g.width h
  have hh : (X:ℝ)^(0.65:ℝ) ≤ H :=
    (rpow_le_rpow_of_exponent_le g.base.le (by norm_num : (0.65:ℝ)≤0.665)).trans h.lower
  apply env_constant (by norm_num) h.order (g.include h he) (by positivity)
  · intro n
    by_cases hn : n ∈ Ioc u v <;> simp [short,constantOn,hn,shortPhase]
  · intro n hn
    obtain ⟨h₁,h₂⟩ := g.start h he hn
    exact_mod_cast (by omega : X ≤ 8*n ∧ n ≤ 8*X)
  · have hx := g.base
    exact (one_div_le_one_div_of_le (by positivity) hh).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · rw [h.card,← mul_div_assoc,mul_one,div_le_iff₀ hw]
    exact h.length

def farEnd (X : ℕ) (B : ℝ) := ⌊exp B * (X:ℝ)⌋₊

lemma far_lower (X : ℕ) (hb : 1 ≤ b) : X ≤ farEnd X b :=
  Nat.le_floor (le_mul_of_one_le_left (by positivity) (one_le_exp (by linarith)))

lemma far_include (hh : exp b ≤ X) : Ioc X (farEnd X b) ⊆ sample X := by
  have h : farEnd X b ≤ X^2 := by
    have hr := (Nat.floor_le (by positivity : 0 ≤ exp b * (X:ℝ))).trans
      (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
    rw [← sq] at hr
    exact_mod_cast hr
  exact Ioc_subset_Ioc (Nat.zero_le X) h

lemma broad_envelope (hx : 1 < (X:ℝ)) (hb : 1 ≤ b) (hh : exp b ≤ X)
    (ha : |a| ≤ 8) :
    Envelope X (8*exp b) (fun n => (a:ℂ)*broad X b n)
      (constantOn X (farEnd X b) (8/X)) := by
  have he := one_le_exp (show 0 ≤ b by linarith)
  have hc : 8 ≤ 8*exp b := by linarith
  have hC : 1 ≤ 8*exp b := by linarith
  have ht : (farEnd X b:ℝ) ≤ exp b * X := Nat.floor_le (by positivity)
  apply env_constant (by positivity) (far_lower X hb) (far_include hh) (by positivity)
  · intro n
    unfold constantOn broad farEnd
    split
    · rename_i hn
      have h₁ := (mem_Ioc.mp hn).1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div,norm_one,Complex.norm_natCast,
        ← mul_div_assoc,mul_one]
      exact (div_le_div_of_nonneg_right ha (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h₁.le))
    · simp
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    exact ⟨(Nat.cast_le.mpr h₁.le).trans (le_mul_of_one_le_left (by positivity) hC),
      (Nat.cast_le.mpr h₂).trans (ht.trans
        (mul_le_mul_of_nonneg_right (by linarith : exp b ≤ 8*exp b) (by positivity)))⟩
  · exact (div_le_div_of_nonneg_right hc (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.65:ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)))
  · rw [Nat.card_Ioc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hl := (Nat.cast_le.mpr (Nat.sub_le (farEnd X b) X)).trans ht
    linarith only [hl]

lemma Grid.ratio (g : Grid X s) (h : LocalRange X H u v e) (hb : 1 ≤ b) :
    |((v:ℝ)-u)/((H:ℝ)*b)| ≤ 8 := by
  have hw := g.width h
  have h₀ : 0 ≤ (v:ℝ)-u := sub_nonneg.mpr (Nat.cast_le.mpr h.order)
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact h.length.trans (by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hb)

lemma Grid.compare_envelope (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (hb : 1 ≤ b) (hh : exp b ≤ X) :
    Envelope X (8+8*exp b) (compareTest X H u v b)
      (fun n => constantOn u v (1/H) n + constantOn X (farEnd X b) (8/X) n) :=
  (g.short_envelope h he 0 0).sub (broad_envelope g.base hb hh (g.ratio h hb))
    (by norm_num) (by positivity)

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortBroad -/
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

lemma log_gap_upper {x : ℝ} (hx : 0 < x) : log (x+1) - log x ≤ 1/x := by
  rw [← log_div (by positivity) hx.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans_eq
  rw [add_div,div_self hx.ne']
  ring

lemma log_gap_lower {x : ℝ} (hx : 0 < x) : 1/(x+1) ≤ log (x+1) - log x := by
  have hh := log_le_sub_one_of_pos (by positivity : 0 < x/(x+1))
  rw [log_div hx.ne' (by positivity)] at hh
  have he : x/(x+1)+1/(x+1) = 1 := by rw [← add_div,div_self (by positivity)]
  linarith only [hh,he]

lemma local_harmonic {u v : ℕ} (hl : 1 ≤ u) (h : u ≤ v) :
    log ((v:ℝ)+1)-log ((u:ℝ)+1) ≤ (∑ n ∈ Ioc u v, 1/(n:ℝ)) ∧
    (∑ n ∈ Ioc u v, 1/(n:ℝ)) ≤ log (v:ℝ)-log (u:ℝ) := by
  induction v,h using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    have hp : 0 < (v:ℝ) := by exact_mod_cast hl.trans h
    rw [sum_Ioc_succ_top h,Nat.cast_succ]
    exact ⟨by linarith only [ih.1,log_gap_upper (by positivity : 0 < (v:ℝ)+1)],
      by linarith only [ih.2,log_gap_lower hp]⟩

lemma broad_amount (hx : 1 < (X:ℝ)) (hb : 1 ≤ b) :
    |(∑ n ∈ Ioc X (farEnd X b), 1/(n:ℝ)) - b| ≤ 1/(X:ℝ) := by
  have hX : 1 ≤ X := by exact_mod_cast hx.le
  have hh := local_harmonic hX (far_lower X hb)
  have hn := hX.trans (far_lower X hb)
  have h₁ : log (farEnd X b:ℝ) ≤ b+log (X:ℝ) := by
    have he := log_le_log (by positivity : (0:ℝ)<farEnd X b)
      (Nat.floor_le (by positivity : 0 ≤ exp b * X))
    rwa [log_mul (by positivity) (by positivity),log_exp] at he
  have h₂ : b+log (X:ℝ) ≤ log ((farEnd X b:ℝ)+1) := by
    have he := log_le_log (by positivity : 0 < exp b * (X:ℝ))
      (Nat.lt_floor_add_one _).le
    rwa [log_mul (by positivity) (by positivity),log_exp] at he
  have hh' := log_gap_upper (by positivity : (0:ℝ)<X)
  exact abs_le.mpr ⟨by linarith only [h₂,hh.1,hh'],by linarith only [h₁,hh.2,(by positivity : 0 ≤ 1/(X:ℝ))]⟩

lemma broad_sum (hh : exp b ≤ X) :
    total X (broad X b) = Complex.ofReal (∑ n ∈ Ioc X (farEnd X b), 1/(n:ℝ)) := by
  unfold total broad
  rw [← show farEnd X b = ⌊exp b * (X:ℝ)⌋₊ from rfl,local_sum (far_include hh) (fun n => 1/(n:ℂ))]
  simp

lemma broad_loss (hb : 1 ≤ b) (hh : exp b ≤ X) (hq : 1 ≤ q) :
    loss X (broad X b) q ≤ 1/(X:ℝ) := by
  have hx : 0 < (X:ℝ) := (exp_pos _).trans_le hh
  have he : progression X (broad X b) q - total X (broad X b)/q =
      Complex.ofReal (diffSum q X (farEnd X b) (fun n => 1/(n:ℝ))) := by
    rw [broad_sum hh]
    unfold progression broad diffSum
    rw [← show farEnd X b = ⌊exp b * (X:ℝ)⌋₊ from rfl,local_progression (far_include hh) (fun n => 1/(n:ℂ))]
    simp only [smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_sum,
      Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_inv_mul]
  rw [loss,he,Complex.norm_real,Real.norm_eq_abs]
  exact (diff_harmonic hq (far_lower X hb)).trans
    (one_div_le_one_div_of_le hx (by simp))

lemma total_sub (F F' : ℕ → ℂ) (c : ℂ) :
    total X (fun n => F n - c*F' n) = total X F - c*total X F' := by
  simp only [total,sum_sub_distrib,mul_sum]

lemma loss_sub (F F' : ℕ → ℂ) (c : ℂ) (q : ℕ) :
    loss X (fun n => F n - c*F' n) q ≤ loss X F q + ‖c‖*loss X F' q := by
  unfold loss
  rw [total_sub,← norm_mul]
  have he : progression X (fun n => F n - c*F' n) q =
      progression X F q - c*progression X F' q := by
    simp only [progression,sum_sub_distrib,mul_sum]
  rw [he,sub_div,sub_sub_sub_comm,mul_div_assoc,← mul_sub]
  exact norm_sub_le _ _

lemma Grid.compare_total (g : Grid X s) (h : LocalRange X H u v e)
    (he : 0 ≤ e) (hb : 1 ≤ b) (hh : exp b ≤ X) :
    ‖total X (compareTest X H u v b)‖ ≤ 8/X := by
  let t := ((v:ℝ)-u)/((H:ℝ)*b)
  have hb' : 0 < b := by linarith
  have ht := g.ratio h hb
  have hf : total X (short X H u v 0 0) = Complex.ofReal (t*b) := by
    rw [short_total (g.include h he)]
    have hp : t*b = ((v:ℝ)-u)/H := by unfold t; field_simp
    rw [hp,← h.card]
    simp [shortPhase]
  unfold compareTest
  rw [total_sub,hf,broad_sum hh,Complex.ofReal_mul,← mul_sub,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm]
  exact (mul_le_mul ht (broad_amount g.base hb) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

lemma Grid.compare_spread (g : Grid X s) (h : LocalRange X H u v e)
    (he : 0 ≤ e) (hb : 1 ≤ b) (hh : exp b ≤ X) :
    spread X (upto X) (compareTest X H u v b) ≤ 1/s^2 := by
  have hw := g.width h
  have hx := g.base
  have hH : H ≤ X := by have := g.fits h he; omega
  apply g.even_spread h
  intro q hq
  have hp := (mem_Icc.mp hq).1
  unfold compareTest
  apply (loss_sub (X:=X) _ _ _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  have h' := g.short_loss h he hp 0
  simp only [abs_zero,mul_zero,zero_mul,zero_add] at h'
  apply (add_le_add h' (mul_le_mul (g.ratio h hb) (broad_loss hb hh hp)
    (norm_nonneg _) (by norm_num))).trans
  have h₁ := one_div_le_one_div_of_le hw (Nat.cast_le.mpr hH)
  apply (add_le_add_right (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤8)) _).trans
  rw [← mul_div_assoc,mul_one,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [g.step (by decide : 1 ≤ 11)]) hw.le

theorem comparison_inputs (he : 0 < e) (hb : 1 ≤ b) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, LocalRange X H u v e →
      ∃ G, Envelope X (8+8*exp b) (compareTest X H u v b) G ∧
      ‖total X (compareTest X H u v b)‖ ≤ η ∧
      spread X (upto X) (compareTest X H u v b) ≤ η/log (X:ℝ) := by
  filter_upwards [ev_grid,ev_real (exp b),ev_real (8/η),
    ev_pow (by norm_num : (0:ℝ)<0.001) (1/η)] with X g hh hx hs
  intro H u v h
  have hX := g.base
  refine ⟨_,g.compare_envelope h he.le hb hh,(g.compare_total h he.le hb hh).trans ?_,
    (g.compare_spread h he.le hb hh).trans ?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hη).mp hx
  · have hs' := g.pos
    have hW := log_pos hX
    have hh' : 1 ≤ η * ruler X := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hs
    rw [div_le_div_iff₀ (by positivity) hW,one_mul,sq,← mul_assoc]
    exact g.logs.trans (le_mul_of_one_le_left hs'.le hh')

end Transfer
end Erdos470.Elementary
end
end

/- ## ShortAll -/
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

theorem short_reduction (hc : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (K : ℕ) (η E : ℝ), 0 < δ ∧ δ ≤ 0.001 ∧ (K:ℝ)*δ = 2 ∧
    1 ≤ K ∧ 0 < η ∧ 0 < E ∧
    ∀ᶠ X : ℕ in atTop, ∀ (F : ℕ → ℂ) (G : ℕ → ℝ),
      Envelope X C F G → ‖total X F‖ ≤ η →
      spread X (upto X) F ≤ η/log (X:ℝ) →
      (∀ k < K, smallFactors X δ k F ≤ E) → ‖against X F‖ ≤ ε := by
  obtain ⟨δ,K,η,hδ,hδ',hK,hk,hη,ht⟩ := transfer hc (half_pos hε)
  let E := (ε/2)/(K:ℝ)
  refine ⟨δ,K,η,E,hδ,hδ',hK,hk,hη,by unfold E; positivity,?_⟩
  have he := ht 0.6 (by norm_num) le_rfl
  rw [show (0.6:ℝ)+0.02=0.62 by norm_num,show (1:ℝ)-0.6=0.4 by norm_num] at he
  filter_upwards [he,ev_pow_one] with X h hx
  intro F G hf hm hs hb
  have ha := h F G hf hm hs
  have hh := combined_bound (z:=⌊(X:ℝ)^δ⌋₊) (M:=⌊(X:ℝ)^(0.4:ℝ)⌋₊) (F:=F)
    (E:=E) (K:=K) hx hb
  have hy : K*E = ε/2 := mul_div_cancel₀ _ (by positivity : (K:ℝ) ≠ 0)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ha hh).trans_eq (by rw [hy,add_halves]))

theorem comparison_of_small (hsmall : SmallComparison) : TestComparison := by
  intro e b ε he he' hb hε
  have hc : 1 ≤ 8+8*exp b := by linarith only [exp_pos b]
  obtain ⟨δ,K,η,E,hδ,hδ',hK,_,hη,hE,ht⟩ := short_reduction hc hε
  have hh : ∀ᶠ X : ℕ in atTop, ∀ k ∈ range K, ∀ H u v : ℕ, LocalRange X H u v e →
      smallFactors X δ k (compareTest X H u v b) ≤ E :=
    (eventually_all_finset _).mpr (fun k hk => hsmall hδ hδ' hK (mem_range.mp hk) he he' hb hE)
  filter_upwards [ht,hh,comparison_inputs he hb hη] with X ht hh hi
  intro H u v h
  obtain ⟨G,hg,hm,hs⟩ := hi H u v h
  exact ht _ G hg hm hs (fun k hk => hh k (mem_range.mpr hk) H u v h)

theorem oscillation_of_small (hsmall : SmallOscillation) : TestOscillation := by
  intro e T ε he he' hT hε p q hq
  obtain ⟨δ,K,η,E,hδ,hδ',hK,hk,hη,hE,ht⟩ :=
    short_reduction (by norm_num : (1:ℝ)≤8) (half_pos hε)
  let c := (p:ℝ)/q
  let I := @Finset.univ (Fin K) _
  have hi : I.Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have hh (k : Fin K) : ∃ A : ℝ, 1 ≤ A ∧
      ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v e →
        |β| ≤ T * H / X → (p ≠ 0 ∨ A ≤ |β| * H) →
        smallFactors X δ k.val (short X H u v c β) ≤ E :=
    hsmall hδ hδ' hK k.isLt he he' hT hE p q hq
  choose A hA ha using hh
  obtain ⟨B,hB,hb⟩ := oscillatory c T he (lt_min hη (half_pos hε))
  let U := max B (I.sup' hi A)
  refine ⟨U,hB.trans (le_max_left _ _),?_⟩
  filter_upwards [ht,hb,Filter.eventually_all.mpr ha,ev_grid] with X ht hb ha g
  intro H u v β h hβ hU
  have hc : c ≠ 0 ∨ B ≤ |β| * H :=
    hU.imp (fun hp => div_ne_zero (by exact_mod_cast hp) (by positivity))
      (fun hu => (le_max_left _ _).trans hu)
  obtain ⟨hm,hs⟩ := hb H u v β h hβ hc
  have h₁ := g.short_envelope h he.le c β
  have h₂ := ht _ _ h₁ (hm.trans (min_le_left _ _)) (hs.trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (log_pos g.base).le))
  have ht' : ‖against X (short X H u v c β)‖ ≤ ε/2 := by
    apply h₂
    intro k hkk
    apply ha ⟨k,hkk⟩ H u v β h hβ
    have hu : A ⟨k,hkk⟩ ≤ U := (le_sup' A (mem_univ _)).trans (le_max_right _ _)
    exact hU.imp id (fun h' => hu.trans h')
  exact (norm_sub_le _ _).trans ((add_le_add ht' (hm.trans (min_le_right _ _))).trans_eq
    (add_halves _))

end Transfer
end Erdos470.Elementary
end
end

/- ## ProdBox -/
section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {k X n : ℕ} {δ a b : ℝ}

def prodBox (X : ℕ) (a b : Fin k → ℝ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => band X (a i) (b i)

def boxWeight (X : ℕ) (δ : ℝ) (ξ : Fin k → ℕ → ℂ) (v : Fin k → ℕ) : ℂ :=
  ∏ i, (rho ⌊(X:ℝ)^δ⌋₊ (v i) : ℂ) * ξ i (v i)

def boxCoeff (X : ℕ) (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ v ∈ prodBox X a b with (∏ i, v i) = n, boxWeight X δ ξ v

def boxSum (X : ℕ) (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ)
    (θ : ℝ) (test : ℝ → ℝ) : ℂ :=
  ∑ v ∈ prodBox X a b,
    let n := ∏ i, v i
    (log (X:ℝ) : ℂ) * boxWeight X δ ξ v / n *
      phase (θ * log (n:ℝ)) * (test (log ((n:ℝ)/X)) : ℂ)

def sharpTest (Y d e : ℝ) (x : ℝ) : ℝ := if d / Y < x ∧ x ≤ e / Y then Y else 0

open Filter in
def HasSharpBox (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ) : Prop :=
  (∀ C ε : ℝ, 0 < C → 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
    ∀ Y d e θ : ℝ, (X:ℝ)^((1:ℝ)/3) ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      -C ≤ d → d ≤ e → e ≤ C → A * Y ≤ |θ| → |θ| ≤ (X:ℝ)^2 / 2 →
      ‖boxSum X δ a b ξ θ (sharpTest Y d e)‖ ≤ ε) ∧
  (∀ C B ε : ℝ, 0 < C → 0 < B → 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ Y d e : ℝ, (X:ℝ)^((1:ℝ)/3) ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      -C ≤ d → d ≤ e → e ≤ C →
      ‖boxSum X δ a b ξ 0 (sharpTest Y d e) -
        (((e-d)/B:ℝ):ℂ) * boxSum X δ a b ξ 0 (sharpTest 1 0 B)‖ ≤ ε)

theorem prod_mem_band_iff : n ∈ band X a b ↔ (X:ℝ)^a < n ∧ (n:ℝ) ≤ (X:ℝ)^b := by
  rw [band, mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity)]

theorem prod_band_pos (h : n ∈ band X a b) : 0 < n := by
  exact (Nat.cast_pos (α := ℝ)).mp
    (lt_of_le_of_lt (by positivity) (prod_mem_band_iff.mp h).1)

theorem prod_band_log_le (hX : 0 < X) (h : n ∈ band X a b) :
    log (n:ℝ) ≤ b * log (X:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos h
  exact (Real.log_le_log hp (prod_mem_band_iff.mp h).2).trans_eq
    (Real.log_rpow (by positivity) _)

variable {a b : Fin k → ℝ} {v : Fin k → ℕ}

theorem mem_prodBox : v ∈ prodBox X a b ↔ ∀ i, v i ∈ band X (a i) (b i) :=
  Fintype.mem_piFinset

theorem prodBox_pos (hv : v ∈ prodBox X a b) (i : Fin k) : 0 < v i :=
  prod_band_pos (mem_prodBox.mp hv i)

theorem prodBox_band (hk : 0 < k) (hX : 0 < X) (hv : v ∈ prodBox X a b) :
    (∏ i, v i) ∈ band X (∑ i, a i) (∑ i, b i) := by
  have hX' : 0 < (X:ℝ) := by exact_mod_cast hX
  have hm (i : Fin k) := prod_mem_band_iff.mp (mem_prodBox.mp hv i)
  rw [prod_mem_band_iff, Nat.cast_prod, Real.rpow_sum_of_pos hX', Real.rpow_sum_of_pos hX']
  exact ⟨prod_lt_prod (fun _ _ => by positivity) (fun i _ => (hm i).1.le)
    ⟨⟨0,hk⟩, mem_univ _, (hm _).1⟩, prod_le_prod (fun _ _ => by positivity)
      (fun i _ => (hm i).2)⟩

private theorem prodBox_card_le (hv : 0 < n) :
    ((prodBox X a b).filter fun v => (∏ i, v i) = n).card ≤ (n.divisors.card)^k := by
  let D : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => n.divisors
  have hd : D.card = n.divisors.card ^ k := by simp [D, Fintype.card_piFinset]
  rw [← hd]
  apply card_le_card
  intro v hv'
  apply Fintype.mem_piFinset.mpr
  intro i
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hv').2 ▸ dvd_prod_of_mem v (mem_univ i), hv.ne'⟩

variable {ξ : Fin k → ℕ → ℂ}

theorem boxWeight_le_one (hξ : ∀ i n, ‖ξ i n‖ ≤ 1) :
    ‖boxWeight X δ ξ v‖ ≤ 1 := by
  rw [boxWeight, norm_prod]
  apply prod_le_one (fun i _ => norm_nonneg _)
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rho_nonneg _ _)]
  exact mul_le_one₀ (rho_le_one _ _) (norm_nonneg _) (hξ _ _)

theorem boxWeight_rough (hw : boxWeight X δ ξ v ≠ 0) :
    Rough ⌊(X:ℝ)^δ⌋₊ (∏ i, v i) := by
  apply rough_prod
  intro i hi
  by_contra hn
  apply hw
  apply prod_eq_zero hi
  simp [rho, hn]

theorem boxCoeff_bound (hδ : 0 < δ) (a b : Fin k → ℝ) (hξ : ∀ i n, ‖ξ i n‖ ≤ 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ n ∈ band X (∑ i, a i) (∑ i, b i), ‖boxCoeff X δ a b ξ n‖ ≤ M := by
  obtain ⟨C,hC⟩ := divisor_bound hδ (∑ i, b i)
  refine ⟨(C:ℝ)^k + 1, by simp, ?_⟩
  intro X hX n hn
  by_cases h : Rough ⌊(X:ℝ)^δ⌋₊ n
  · have h₁ := hC X hX n (prod_mem_band_iff.mp hn).2 h
    have h₂ := (prodBox_card_le (X:=X) (a:=a) (b:=b) (prod_band_pos hn)).trans
      (Nat.pow_le_pow_left h₁ k)
    unfold boxCoeff
    apply (norm_sum_le_of_le _ (fun v _ => boxWeight_le_one (X:=X) (δ:=δ) (v:=v) hξ)).trans
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact le_add_of_le_of_nonneg (by exact_mod_cast h₂) zero_le_one
  · have hz : boxCoeff X δ a b ξ n = 0 := by
      apply sum_eq_zero
      intro v hv
      by_contra hw
      exact h ((mem_filter.mp hv).2 ▸ boxWeight_rough hw)
    rw [hz, norm_zero]
    positivity

theorem sum_prodBox (hk : 0 < k) (hX : 0 < X) (F : ℕ → ℂ) :
    (∑ v ∈ prodBox X a b, boxWeight X δ ξ v * F (∏ i, v i)) =
      ∑ n ∈ band X (∑ i, a i) (∑ i, b i), boxCoeff X δ a b ξ n * F n := by
  rw [← sum_fiberwise_of_maps_to (g := fun v : Fin k → ℕ => ∏ i, v i)
    (fun _ hv => prodBox_band (a:=a) (b:=b) hk hX hv)]
  apply sum_congr rfl
  intro n _
  rw [boxCoeff, Finset.sum_mul]
  exact sum_congr rfl fun _ hv => by rw [(mem_filter.mp hv).2]

theorem phase_sum {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]

theorem prod_harmonic_eq (hk : 0 < k) (hX : 0 < X) (u : ℝ) :
    (∏ i, harmonic X ⌊(X:ℝ)^δ⌋₊ (a i) (b i) (ξ i) u) =
      ∑ n ∈ band X (∑ i, a i) (∑ i, b i),
        (boxCoeff X δ a b ξ n / n) * phase (u * log (n:ℝ)) := by
  let F (n : ℕ) := phase (u * log (n:ℝ)) / n
  trans ∑ v ∈ prodBox X a b, boxWeight X δ ξ v * F (∏ i, v i)
  · unfold harmonic
    rw [Finset.prod_univ_sum (κ := fun _ : Fin k => ℕ)]
    apply sum_congr rfl
    intro v hv
    have hv' (i : Fin k) (_ : i ∈ univ) : (v i:ℝ) ≠ 0 :=
      (Nat.cast_ne_zero.mpr (prodBox_pos hv i).ne')
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    unfold F boxWeight
    rw [Nat.cast_prod, Real.log_prod hv', Finset.mul_sum, phase_sum, Nat.cast_prod,
      mul_div_assoc]
  · rw [sum_prodBox hk hX]
    exact sum_congr rfl fun n _ => by unfold F; ring

theorem harmonic_pow_eq (m : ℕ) (hm : 0 < m) (hX : 0 < X) (δ a b : ℝ)
    (ξ : ℕ → ℂ) (u : ℝ) :
    (harmonic X ⌊(X:ℝ)^δ⌋₊ a b ξ u) ^ m =
      ∑ n ∈ band X (m*a) (m*b),
        (boxCoeff X δ (fun _ : Fin m => a) (fun _ => b) (fun _ => ξ) n / n) *
          phase (u * log (n:ℝ)) := by
  simpa using prod_harmonic_eq (ξ:=fun _ => ξ) (a:=fun _ => a) (b:=fun _ => b) (δ:=δ)
    hm hX u

end Erdos470.Elementary
end
end

/- ## ProdRanks -/
section

open Finset Real
noncomputable section
namespace Erdos470.Elementary

variable {ι : Type} {k : ℕ}

def levelCount (S : Finset ι) (f : ι → ℝ) (j : ι) : ℕ :=
  (S.filter fun l => f j ≤ f l).card

theorem levelCount_pos (S : Finset ι) (f : ι → ℝ) {j : ι} (hj : j ∈ S) :
    0 < levelCount S f j :=
  Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, le_rfl⟩⟩

theorem levelCount_ge_one (S : Finset ι) (f : ι → ℝ) {j : ι} (hj : j ∈ S) :
    1 ≤ (levelCount S f j : ℝ) :=
  by exact_mod_cast (Nat.succ_le_iff.mpr (levelCount_pos S f hj))

private theorem sum_inv_levelCount_aux (S : Finset ι) (f : ι → ℝ) (T : Finset ι)
    (hT : T ⊆ S) : (∑ j ∈ T, (levelCount S f j : ℝ)⁻¹) ≤ ↑(_root_.harmonic T.card) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T.Nonempty
    · obtain ⟨x, hx, hmin⟩ := T.exists_min_image f he
      have hcard : T.card ≤ levelCount S f x :=
        card_le_card fun j hj => mem_filter.mpr ⟨hT hj, hmin j hj⟩
      have ht : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr he
      have h₁ := ih (T.erase x) (erase_ssubset hx) ((erase_subset x T).trans hT)
      have h₂ : (levelCount S f x : ℝ)⁻¹ ≤ (T.card:ℝ)⁻¹ :=
        inv_anti₀ ht (by exact_mod_cast hcard)
      rw [← sum_erase_add T _ hx]
      refine (add_le_add h₁ h₂).trans_eq ?_
      rw [← card_erase_add_one hx, harmonic_succ]
      push_cast
      rfl
    · simp [not_nonempty_iff_eq_empty.mp he]

theorem sum_inv_levelCount (S : Finset ι) (f : ι → ℝ) :
    (∑ j ∈ S, (levelCount S f j : ℝ)⁻¹) ≤ 1 + log (S.card:ℝ) :=
  (sum_inv_levelCount_aux S f S (Subset.refl _)).trans (harmonic_le_one_add_log _)

private theorem interpolate_rank {r P U M A : ℝ} (hr : 1 ≤ r) (hP : 0 ≤ P)
    (hU : P ≤ U) (hM : 1 ≤ M) (hA : 0.998 ≤ A) (hle : r ^ ((1.01:ℝ)*A) * P ≤ M) :
    r * P ≤ M * U ^ (0.001:ℝ) := by
  have hr₀ : 0 ≤ r := by linarith
  have hM₀ : 0 ≤ M := by linarith
  have h₁ : r ≤ (r ^ ((1.01:ℝ)*A)) ^ (0.999:ℝ) := by
    rw [← Real.rpow_mul hr₀]
    exact (Real.rpow_one r).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
  have h₂ : P = P ^ (0.999:ℝ) * P ^ (0.001:ℝ) := by
    rw [← Real.rpow_add' hP (by norm_num)]
    norm_num
  calc
    r * P = r * (P ^ (0.999:ℝ) * P ^ (0.001:ℝ)) := congrArg (r * ·) h₂
    _ ≤ (r ^ ((1.01:ℝ)*A)) ^ (0.999:ℝ) * (P ^ (0.999:ℝ) * P ^ (0.001:ℝ)) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = (r ^ ((1.01:ℝ)*A) * P) ^ (0.999:ℝ) * P ^ (0.001:ℝ) := by
      rw [Real.mul_rpow (by positivity) hP, mul_assoc]
    _ ≤ M ^ (0.999:ℝ) * U ^ (0.001:ℝ) :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hle (by norm_num))
        (Real.rpow_le_rpow hP hU (by norm_num)) (by positivity) (by positivity)
    _ ≤ M * U ^ (0.001:ℝ) := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hM (show (0.999:ℝ) ≤ 1 by norm_num)).trans_eq
        (Real.rpow_one M)) (Real.rpow_nonneg (hP.trans hU) _)

theorem sum_prod_of_levelCount {S T : Finset ι} (hT : T ⊆ S) (hk : 0 < k)
    (f : Fin k → ι → ℝ) (a : Fin k → ℝ) {M U : ℝ} (hM : 1 ≤ M) (hU : 0 ≤ U)
    (hf : ∀ i j, 0 ≤ f i j) (ha : ∀ i, 0 ≤ a i) (hA : 0.998 ≤ ∑ i, a i)
    (hweak : ∀ i j, j ∈ S → (levelCount S (f i) j : ℝ) ^ ((1.01:ℝ) * a i) * f i j ≤ M)
    (hsmall : ∀ j ∈ T, (∏ i, f i j) ≤ U) :
    (∑ j ∈ T, ∏ i, f i j) ≤ M ^ k * U ^ (0.001:ℝ) * ((k:ℝ) * (1 + log (S.card:ℝ))) := by
  have hM₀ : 0 ≤ M := by linarith
  have hpt (j : ι) (hj : j ∈ T) :
      (∏ i, f i j) ≤ (M ^ k * U ^ (0.001:ℝ)) *
        ∑ i, (levelCount S (f i) j : ℝ)⁻¹ := by
    obtain ⟨i₀, hi₀, hmin⟩ := univ.exists_min_image (fun i => (levelCount S (f i) j : ℝ))
      ⟨⟨0,hk⟩, mem_univ _⟩
    let r : ℝ := levelCount S (f i₀) j
    have hr : 1 ≤ r := levelCount_ge_one S (f i₀) (hT hj)
    have hr₀ : 0 < r := by linarith
    have hprod : r ^ ((1.01:ℝ) * ∑ i, a i) * ∏ i, f i j ≤ M ^ k := by
      rw [Finset.mul_sum, Real.rpow_sum_of_pos hr₀, ← prod_mul_distrib]
      calc
        _ ≤ ∏ _ : Fin k, M := by
          apply prod_le_prod
          · exact fun i _ => mul_nonneg (Real.rpow_nonneg hr₀.le _) (hf i j)
          intro i hi
          exact (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hr₀.le (hmin i hi)
                (mul_nonneg (by norm_num) (ha i))) (hf i j)).trans (hweak i j (hT hj))
        _ = _ := by simp
    have hi := interpolate_rank hr (prod_nonneg fun i _ => hf i j) (hsmall j hj)
      (one_le_pow₀ hM (n := k)) hA hprod
    calc
      _ ≤ (M ^ k * U ^ (0.001:ℝ)) * r⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hr₀, mul_comm]
        exact hi
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun i => (levelCount S (f i) j : ℝ)⁻¹)
          (fun i _ => by positivity) hi₀) (by positivity)
  calc
    _ ≤ ∑ j ∈ T, (M ^ k * U ^ (0.001:ℝ)) * ∑ i, (levelCount S (f i) j : ℝ)⁻¹ :=
      sum_le_sum hpt
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ _ : Fin k, (1 + log (S.card:ℝ)) := by
          apply sum_le_sum
          intro i _
          exact (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans
            (sum_inv_levelCount S (f i))
        _ = _ := by simp [mul_add]

end Erdos470.Elementary
end
end

/- ## ProdGrid -/
section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {X n : ℕ} {a b δ θ : ℝ} {i j : ℤ}

theorem prodGrid_card (X : ℕ) (δ : ℝ) :
    (prodGrid X δ).card = 2 * gridRadius X δ + 1 := by
  rw [prodGrid, Int.card_Icc]
  omega

theorem prodGrid_pos (X : ℕ) (δ : ℝ) : 0 < (prodGrid X δ).card := by
  rw [prodGrid_card]
  omega

theorem prodGrid_mem {i : ℤ} :
    i ∈ prodGrid X δ ↔ -(gridRadius X δ : ℤ) ≤ i ∧ i ≤ (gridRadius X δ : ℤ) :=
  mem_Icc

theorem prodGrid_size (hQ : 0 < gridScale X δ) :
    ((prodGrid X δ).card : ℝ) ≤ gridScale X δ * (X:ℝ)^(0.34:ℝ) + 1 := by
  have hr : (gridRadius X δ : ℝ) ≤ gridScale X δ * (X:ℝ)^(0.34:ℝ) / 3 :=
    Nat.floor_le (by positivity)
  rw [prodGrid_card]
  push_cast
  linarith [show (0:ℝ) ≤ gridRadius X δ by positivity]

theorem gridArg_abs (hQ : 0 < gridScale X δ) (hi : i ∈ prodGrid X δ) :
    |gridArg X δ θ i - θ| ≤ (X:ℝ)^(0.34:ℝ) / 3 := by
  obtain ⟨hi₁, hi₂⟩ := prodGrid_mem.mp hi
  have hi' : |(i:ℝ)| ≤ (gridRadius X δ : ℝ) :=
    abs_le.mpr ⟨by exact_mod_cast hi₁, by exact_mod_cast hi₂⟩
  rw [gridArg, add_sub_cancel_left, abs_div, abs_of_pos hQ, div_le_iff₀ hQ,
    div_mul_eq_mul_div, mul_comm _ (gridScale X δ)]
  exact hi'.trans (Nat.floor_le (by positivity))

theorem gridArg_diameter (hQ : 0 < gridScale X δ) (hi : i ∈ prodGrid X δ)
    (hj : j ∈ prodGrid X δ) :
    |gridArg X δ θ i - gridArg X δ θ j| ≤ (X:ℝ)^(0.34:ℝ) := by
  have ht : 0 ≤ (X:ℝ)^(0.34:ℝ) := by positivity
  exact (abs_sub_le _ θ _).trans (by
    rw [abs_sub_comm θ]
    linarith [gridArg_abs (θ:=θ) hQ hi, gridArg_abs (θ:=θ) hQ hj])

theorem gridArg_sub (X : ℕ) (δ θ : ℝ) (i j : ℤ) :
    gridArg X δ θ i - gridArg X δ θ j = ((i:ℝ) - j) / gridScale X δ := by
  unfold gridArg
  ring

theorem sum_inv_Icc (m : ℕ) :
    (∑ n ∈ Icc 1 m, (n:ℝ)⁻¹) ≤ 1 + log (m:ℝ) := by
  have h := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

theorem sum_inv_injection {ι : Type} {S : Finset ι} {m : ℕ} (f : ι → ℕ)
    (hf : Set.InjOn f ↑S) (hm : ∀ i ∈ S, f i ∈ Icc 1 m) :
    (∑ i ∈ S, (f i:ℝ)⁻¹) ≤ 1 + log (m:ℝ) := by
  rw [← sum_image (f:=fun n : ℕ => (n:ℝ)⁻¹) hf]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans (sum_inv_Icc _)
  exact image_subset_iff.mpr hm

theorem prod_band_harmonic (hX : 1 ≤ (X:ℝ)) (hb : 0 ≤ b) :
    (∑ n ∈ band X a b, (n:ℝ)⁻¹) ≤ 1 + b * log (X:ℝ) := by
  let m := ⌊(X:ℝ)^b⌋₊
  have hx : 0 < (X:ℝ) := by linarith
  have hm : 1 ≤ m := Nat.le_floor (by simpa using Real.one_le_rpow hX hb)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsub : band X a b ⊆ Icc 1 m := fun n hn =>
    mem_Icc.mpr ⟨prod_band_pos hn, (mem_Ioc.mp hn).2⟩
  have hl : log (m:ℝ) ≤ b * log (X:ℝ) :=
    (Real.log_le_log hm' (Nat.floor_le (by positivity))).trans_eq (Real.log_rpow hx b)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((sum_inv_Icc _).trans (by linarith))

theorem prod_band_inv_sub (hX : 1 ≤ (X:ℝ)) (hb : 0 ≤ b) (k : ℕ) :
    (∑ n ∈ band X a b, ((n-k:ℕ):ℝ)⁻¹) ≤ 1 + b * log (X:ℝ) := by
  let m := ⌊(X:ℝ)^b⌋₊
  have hx : 0 < (X:ℝ) := by linarith
  have hm : 1 ≤ m := Nat.le_floor (by simpa using Real.one_le_rpow hX hb)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hl : log (m:ℝ) ≤ b * log (X:ℝ) :=
    (Real.log_le_log hm' (Nat.floor_le (by positivity))).trans_eq (Real.log_rpow hx b)
  let S := (band X a b).filter fun n => k < n
  have hinj : Set.InjOn (fun n => n-k) ↑S := by
    intro n hn j hj h
    have hn' := (mem_filter.mp hn).2
    have hj' := (mem_filter.mp hj).2
    dsimp at h
    omega
  have hmaps (n : ℕ) (hn : n ∈ S) : n-k ∈ Icc 1 m := by
    obtain ⟨hn, hk⟩ := mem_filter.mp hn
    have hn' : n ≤ m := (mem_Ioc.mp hn).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : (∑ n ∈ band X a b, ((n-k:ℕ):ℝ)⁻¹) =
      ∑ n ∈ S, ((n-k:ℕ):ℝ)⁻¹ := by
    rw [show S = _ from rfl, sum_filter]
    apply sum_congr rfl
    intro n _
    split
    · rfl
    · rename_i h
      simp [Nat.sub_eq_zero_of_le (not_lt.mp h)]
  rw [hsum]
  exact (sum_inv_injection (fun n => n-k) hinj hmaps).trans (by linarith)

theorem prod_sum_int_range {M : Type} [AddCommMonoid M] (a b : ℤ) (f : ℤ → M) :
    (∑ i ∈ Icc a b, f i) = ∑ i ∈ range (b+1-a).toNat, f (a+i) := by
  apply sum_bij' (fun i _ => (i-a).toNat) (fun i _ => a+i)
  · intro i hi
    rw [mem_Icc] at hi
    rw [mem_range]
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i hi
    rw [mem_Icc] at hi
    omega
  · intro i hi
    omega
  · intro i hi
    rw [mem_Icc] at hi
    congr 1
    omega

theorem prod_geometric_id (a b : ℤ) (x : ℝ) :
    (∑ i ∈ Icc a b, phase ((i:ℝ) * x)) * (phase x - 1) =
      phase (((a:ℝ)+(b+1-a).toNat) * x) - phase ((a:ℝ)*x) := by
  rw [prod_sum_int_range, Finset.sum_mul]
  convert Finset.sum_range_sub (fun n : ℕ => phase (((a:ℝ)+n)*x)) (b+1-a).toNat using 1
  · apply sum_congr rfl
    intro n hn
    push_cast
    rw [mul_sub, mul_one, ← phase_add]
    congr 2
    ring
  · simp

theorem prod_geometric_le (a b : ℤ) {x : ℝ} (hx : 0 < |x|) (hx' : |x| ≤ 1/2) :
    ‖∑ i ∈ Icc a b, phase ((i:ℝ) * x)‖ ≤ 1 / |x| := by
  let z := ∑ i ∈ Icc a b, phase ((i:ℝ) * x)
  have h : ‖z‖ * ‖phase x-1‖ ≤ 2 := by
    rw [← norm_mul]
    unfold z
    rw [prod_geometric_id]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  rw [le_div_iff₀ hx]
  change ‖z‖ * |x| ≤ 1
  nlinarith [mul_le_mul_of_nonneg_left (le_norm_phase_sub_one hx') (norm_nonneg z)]

theorem prod_geometric_sum (X : ℕ) {δ : ℝ} (hQ : 0 < gridScale X δ) (θ : ℝ)
    {d : ℝ} (hd : 0 < |d|) (hd' : |d| ≤ gridScale X δ / 2) :
    ‖∑ j ∈ prodGrid X δ, phase (gridArg X δ θ j * d)‖ ≤ gridScale X δ / |d| := by
  let Q := gridScale X δ
  have hx : 0 < |d/Q| := by rw [abs_div, abs_of_pos hQ]; exact div_pos hd hQ
  have hx' : |d/Q| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    linarith
  have heq : ∀ j : ℤ, phase (gridArg X δ θ j * d) =
      phase (θ*d) * phase ((j:ℝ) * (d/Q)) := by
    intro j
    rw [← phase_add, gridArg]
    unfold Q
    congr 1
    ring
  simp_rw [heq]
  rw [← Finset.mul_sum, norm_mul, norm_phase, one_mul]
  exact (prod_geometric_le _ _ hx hx').trans_eq
    (by rw [abs_div, abs_of_pos hQ, one_div, inv_div])

theorem sum_inv_toNat {S : Finset ℤ} (d : ℤ → ℤ) (hinj : Function.Injective d)
    (m : ℕ) (hm : ∀ i ∈ S, d i ≤ m) :
    (∑ i ∈ S, ((d i).toNat : ℝ)⁻¹) ≤ 1 + log (m:ℝ) := by
  let T := S.filter fun i => 0 < d i
  have h₁ : Set.InjOn (fun i => (d i).toNat) ↑T := by
    intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    apply hinj
    dsimp at h
    omega
  have h₂ (i : ℤ) (hi : i ∈ T) : (d i).toNat ∈ Icc 1 m := by
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    have := hm i hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  apply le_trans _ (sum_inv_injection (fun i => (d i).toNat) h₁ h₂)
  unfold T
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · rename_i h
    simp [Int.toNat_of_nonpos (not_lt.mp h)]

private theorem sum_grid_row_piece {Q : ℝ} (hQ : 0 < Q) {i j : ℤ} (hij : j < i) :
    (1 + |((i:ℝ) - j)/Q|)⁻¹ ≤ Q * ((i-j).toNat:ℝ)⁻¹ := by
  have hij' : (j:ℝ) < i := by exact_mod_cast hij
  rw [abs_div, abs_of_pos hQ, abs_of_pos (sub_pos.mpr hij'),
    ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub,
    ← div_eq_mul_inv, ← inv_div ((i:ℝ) - j) Q]
  exact inv_anti₀ (div_pos (sub_pos.mpr hij') hQ) (le_add_of_nonneg_left zero_le_one)

private theorem grid_row_piece {Q : ℝ} (hQ : 0 < Q) (i j : ℤ) :
    (1 + |((i:ℝ) - j)/Q|)⁻¹ ≤
      (if i = j then 1 else 0) +
        Q * (((i-j).toNat:ℝ)⁻¹ + ((j-i).toNat:ℝ)⁻¹) := by
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg h.ne, zero_add, Int.toNat_of_nonpos (by omega), Nat.cast_zero, inv_zero,
      zero_add, abs_div, abs_sub_comm, ← abs_div]
    exact sum_grid_row_piece hQ h
  · simp [h]
  · rw [if_neg h.ne', zero_add, Int.toNat_of_nonpos (z := j - i) (by omega),
      Nat.cast_zero, inv_zero, add_zero]
    exact sum_grid_row_piece hQ h

theorem prod_grid_row (hQ : 0 < gridScale X δ) {S : Finset ℤ} (hS : S ⊆ prodGrid X δ)
    (hi : i ∈ S) :
    (∑ j ∈ S, (1 + |gridArg X δ θ i - gridArg X δ θ j|)⁻¹) ≤
      1 + 2 * gridScale X δ * (1 + log ((prodGrid X δ).card:ℝ)) := by
  have hi' := prodGrid_mem.mp (hS hi)
  let m := (prodGrid X δ).card
  have hleft : ∀ j ∈ S, i-j ≤ (m:ℤ) := by
    intro j hj
    have hj' := prodGrid_mem.mp (hS hj)
    unfold m
    rw [prodGrid_card]
    omega
  have hright : ∀ j ∈ S, j-i ≤ (m:ℤ) := by
    intro j hj
    have hj' := prodGrid_mem.mp (hS hj)
    unfold m
    rw [prodGrid_card]
    omega
  have h₁ := sum_inv_toNat (S:=S) (fun j => i-j) (by intro a b h; dsimp at h; omega) m hleft
  have h₂ := sum_inv_toNat (S:=S) (fun j => j-i) (by intro a b h; dsimp at h; omega) m hright
  simp_rw [gridArg_sub]
  apply (sum_le_sum (s:=S) (fun j _ => grid_row_piece hQ i j)).trans
  rw [sum_add_distrib, sum_ite_eq, if_pos hi, ← Finset.mul_sum, sum_add_distrib]
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hQ.le
  unfold m at h₃
  linarith

end Erdos470.Elementary
end
end

/- ## ProdSquare -/
section

open Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def samplePoly (X : ℕ) (δ b c : ℝ) (α : ℕ → ℂ) (θ : ℝ) (j : ℤ) : ℂ :=
  ∑ n ∈ band X b c, α n * phase (gridArg X δ θ j * log (n:ℝ))

private def gridCorr (X : ℕ) (δ θ : ℝ) (n k : ℕ) : ℂ :=
  ∑ j ∈ prodGrid X δ, phase (gridArg X δ θ j * (log (n:ℝ) - log (k:ℝ)))

variable {X n k : ℕ} {δ b c θ M : ℝ} {α : ℕ → ℂ}

private theorem mean_sq_expand (X : ℕ) (δ b c θ : ℝ) (α : ℕ → ℂ) :
    ((∑ j ∈ prodGrid X δ, ‖samplePoly X δ b c α θ j‖^2 : ℝ):ℂ) =
      ∑ n ∈ band X b c, ∑ k ∈ band X b c, (α n * conj (α k)) * gridCorr X δ θ n k := by
  have h := weighted_gram_expand (band X b c) (prodGrid X δ)
    (fun n j => phase (gridArg X δ θ j * log (n:ℝ))) α (fun _ => 1)
  simpa only [one_mul, Complex.ofReal_one, samplePoly, gridCorr, mul_sub, phase_sub] using h

private theorem log_gap_bound {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (((n-k:ℕ):ℝ) / n) ≤ log (n:ℝ) - log (k:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : (0:ℝ) < n := by exact_mod_cast hk.trans hkn
  have h := Real.log_le_sub_one_of_pos (div_pos hk' hn')
  rw [Real.log_div hk'.ne' hn'.ne'] at h
  rw [Nat.cast_sub hkn.le, sub_div, div_self hn'.ne']
  linarith

private theorem gridCorr_off_le (hX : 0 < X) (hQ : 0 < gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2)
    (hn : n ∈ band X b c) (hk : k ∈ band X b c) (hkn : k < n) :
    ‖gridCorr X δ θ n k‖ ≤ gridScale X δ * (n:ℝ) * ((n-k:ℕ):ℝ)⁻¹ := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast prod_band_pos hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos hn
  have hdiff : 0 < ((n-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have h₁ := log_gap_bound (prod_band_pos hk) hkn
  have h₂ := (div_pos hdiff hn').trans_le h₁
  have h₃ : |log (n:ℝ) - log (k:ℝ)| ≤ gridScale X δ / 2 := by
    rw [abs_of_pos h₂]
    have hl : 0 ≤ log (k:ℝ) := Real.log_nonneg (by exact_mod_cast prod_band_pos hk)
    exact (sub_le_self _ hl).trans ((prod_band_log_le hX hn).trans hc)
  apply (prod_geometric_sum X hQ θ (abs_pos.mpr h₂.ne') h₃).trans
  rw [abs_of_pos h₂, ← div_eq_mul_inv, div_le_div_iff₀ h₂ hdiff]
  have := (div_le_iff₀ hn').mp h₁
  exact (mul_le_mul_of_nonneg_left this hQ.le).trans_eq (by ring)

private theorem gridCorr_swap (X : ℕ) (δ θ : ℝ) (n k : ℕ) :
    ‖gridCorr X δ θ n k‖ = ‖gridCorr X δ θ k n‖ := by
  rw [← Complex.norm_conj (gridCorr X δ θ n k)]
  unfold gridCorr
  simp_rw [map_sum, ← phase_neg, ← mul_neg, neg_sub]

private theorem poly_off_le (hX : 0 < X) (hQ : 0 < gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2) (hM : 0 ≤ M)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹)
    (hn : n ∈ band X b c) (hk : k ∈ band X b c) (hkn : k < n) :
    ‖α n‖ * ‖α k‖ * ‖gridCorr X δ θ n k‖ ≤
      M^2 * gridScale X δ * ((k:ℝ)⁻¹ * ((n-k:ℕ):ℝ)⁻¹) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos hn
  have h₁ := mul_le_mul (hα n hn) (hα k hk) (norm_nonneg _) (by positivity)
  refine (mul_le_mul h₁ (gridCorr_off_le hX hQ hc hn hk hkn) (norm_nonneg _)
      (by positivity)).trans_eq ?_
  field_simp

private theorem poly_diag_le (hX : 0 < X) (hM : 0 ≤ M)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹) (hn : n ∈ band X b c) :
    ‖α n‖ * ‖α n‖ * ‖gridCorr X δ θ n n‖ ≤
      M^2 * ((prodGrid X δ).card / (X:ℝ)^b) * (n:ℝ)⁻¹ := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have h₁ := inv_anti₀ (Real.rpow_pos_of_pos hx b) (prod_mem_band_iff.mp hn).1.le
  have h₂ := (hα n hn).trans (mul_le_mul_of_nonneg_left h₁ hM)
  have h₃ : ‖gridCorr X δ θ n n‖ = ((prodGrid X δ).card:ℝ) := by
    simp [gridCorr]
  rw [h₃]
  have h₄ := mul_le_mul h₂ (hα n hn) (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_eq (by ring)

private theorem poly_pair_le (hX : 0 < X) (hQ : 0 < gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2) (hM : 0 ≤ M)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹)
    (hn : n ∈ band X b c) (hk : k ∈ band X b c) :
    ‖(α n * conj (α k)) * gridCorr X δ θ n k‖ ≤
      (if n=k then M^2 * ((prodGrid X δ).card / (X:ℝ)^b) * (n:ℝ)⁻¹ else 0) +
      M^2 * gridScale X δ *
        ((k:ℝ)⁻¹ * ((n-k:ℕ):ℝ)⁻¹ + (n:ℝ)⁻¹ * ((k-n:ℕ):ℝ)⁻¹) := by
  rw [norm_mul, norm_mul, Complex.norm_conj]
  rcases lt_trichotomy k n with h|h|h
  · rw [if_neg h.ne', Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, inv_zero,
      mul_zero, add_zero, zero_add]
    exact poly_off_le hX hQ hc hM hα hn hk h
  · subst k
    simpa using poly_diag_le (θ:=θ) (δ:=δ) hX hM hα hn
  · rw [if_neg h.ne, Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, inv_zero,
      mul_zero, zero_add, zero_add, mul_comm ‖α n‖, gridCorr_swap]
    exact poly_off_le hX hQ hc hM hα hk hn h

private theorem sum_off_le (hX : 1 ≤ (X:ℝ)) (hc : 0 ≤ c) :
    (∑ n ∈ band X b c, ∑ k ∈ band X b c,
       (n:ℝ)⁻¹ * ((k-n:ℕ):ℝ)⁻¹) ≤ (1 + c * log (X:ℝ))^2 := by
  have hl := Real.log_nonneg hX
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ band X b c, (n:ℝ)⁻¹ * (1 + c * log (X:ℝ)) :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (prod_band_inv_sub hX hc n)
        (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul, pow_two]
      exact mul_le_mul_of_nonneg_right (prod_band_harmonic hX hc) (by positivity)

theorem prod_mean_sq_card (hX : 1 ≤ (X:ℝ)) (hQ : 0 < gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2) (hc' : 0 ≤ c) (hM : 0 ≤ M)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹) (θ : ℝ) :
    (∑ j ∈ prodGrid X δ, ‖samplePoly X δ b c α θ j‖^2) ≤
      M^2 * ((prodGrid X δ).card / (X:ℝ)^b) * (1 + c * log (X:ℝ)) +
      M^2 * gridScale X δ * (2 * (1 + c * log (X:ℝ))^2) := by
  have hX' : 0 < X := by exact_mod_cast hX
  have hn : 0 ≤ ∑ j ∈ prodGrid X δ, ‖samplePoly X δ b c α θ j‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [← abs_of_nonneg hn, ← Real.norm_eq_abs, ← Complex.norm_real, mean_sq_expand]
  apply (norm_sum_le_of_le _ (fun n hn => norm_sum_le_of_le _
    (fun k hk => poly_pair_le (θ:=θ) hX' hQ hc hM hα hn hk))).trans
  simp_rw [sum_add_distrib, sum_ite_eq]
  apply add_le_add
  · have hdiag :
        (∑ n ∈ band X b c, if n ∈ band X b c then M^2 *
          ((prodGrid X δ).card / (X:ℝ)^b) * (n:ℝ)⁻¹ else 0) =
        M^2 * ((prodGrid X δ).card / (X:ℝ)^b) * ∑ n ∈ band X b c, (n:ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ hn => if_pos hn
    rw [hdiag]
    exact mul_le_mul_of_nonneg_left (prod_band_harmonic hX hc') (by positivity)
  · simp_rw [← Finset.mul_sum, sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.sum_comm, two_mul]
    exact add_le_add (sum_off_le hX hc') (sum_off_le hX hc')

private theorem square_bound_aux {Q T N H G : ℝ}
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hN : 0 < N) (hH : 1 ≤ H)
    (hG : G ≤ Q*T + 1) (M : ℝ) :
    M^2 * (G/N) * H + M^2 * Q * (2 * H^2) ≤
      (2 * M^2 * Q * H^2) * (1 + T/N) := by
  have hH₀ : 0 ≤ H := by linarith
  have hQ₀ : 0 ≤ Q := by linarith
  have hT₀ : 0 ≤ T := by linarith
  have hg : G ≤ 2*Q*T := by nlinarith
  have hh : H ≤ H^2 := by nlinarith
  calc
    _ ≤ M^2 * ((2*Q*T)/N) * H^2 + M^2 * Q * (2 * H^2) := by
      apply add_le_add_left
      exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hN.le)
        (sq_nonneg _)) hh hH₀ (by positivity)
    _ = _ := by ring

theorem prod_level_first (hX : 1 ≤ (X:ℝ)) (hQ : 1 ≤ gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2) (hc' : 0 ≤ c) (hM : 0 ≤ M)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹) {E : Finset ℤ}
    (hE : E ⊆ prodGrid X δ) {V : ℝ} (hV : 0 ≤ V)
    (hv : ∀ j ∈ E, V ≤ ‖samplePoly X δ b c α θ j‖) :
    (E.card:ℝ)*V^2 ≤
      (2 * M^2 * gridScale X δ * (1 + c * log (X:ℝ))^2) *
      (1 + (X:ℝ)^(0.34:ℝ) / (X:ℝ)^b) := by
  have hQ' : 0 < gridScale X δ := by linarith
  have hx : 0 < (X:ℝ) := by linarith
  have hl : 0 ≤ log (X:ℝ) := Real.log_nonneg hX
  calc
    _ = ∑ _ ∈ E, V^2 := by simp
    _ ≤ ∑ j ∈ E, ‖samplePoly X δ b c α θ j‖^2 :=
      sum_le_sum fun j hj => pow_le_pow_left₀ hV (hv j hj) _
    _ ≤ ∑ j ∈ prodGrid X δ, ‖samplePoly X δ b c α θ j‖^2 :=
      sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := (prod_mean_sq_card hX hQ' hc hc' hM hα θ).trans
      (square_bound_aux hQ (Real.one_le_rpow hX (by norm_num)) (by positivity)
        (le_add_of_nonneg_right (by positivity)) (prodGrid_size hQ') M)

end Erdos470.Elementary
end
end

/- ## ProdSegments -/
section

open Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

private theorem prod_partition {ι : Type} (S : Finset ι) (u : ι → ℝ)
    {θ T L A B : ℝ} (hT : 0 ≤ T) (hL : 0 < L) (hB : 0 ≤ B)
    (hu : ∀ i ∈ S, |u i - θ| ≤ T)
    (hseg : ∀ E ⊆ S, (∀ i ∈ E, ∀ j ∈ E, |u i - u j| ≤ L) → (E.card:ℝ) * A ≤ B) :
    (S.card:ℝ) * A ≤ (1 + 2*T/L) * B := by
  let v i := u i - θ + T
  let f i := ⌊v i / L⌋₊
  let m := ⌊2*T/L⌋₊ + 1
  have hv (i : ι) (hi : i ∈ S) : 0 ≤ v i ∧ v i ≤ 2*T := by
    have := abs_le.mp (hu i hi)
    unfold v
    constructor <;> linarith
  have hf (i : ι) (hi : i ∈ S) : (f i:ℝ) * L ≤ v i ∧ v i < ((f i:ℝ) + 1)*L :=
    ⟨(le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg (hv i hi).1 hL.le)),
     (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)⟩
  have hmap : Set.MapsTo f ↑S ↑(range m) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hv i hi).2 hL.le)))
  have hcard : (m:ℝ) ≤ 1 + 2*T/L := by
    unfold m
    rw [Nat.cast_add, Nat.cast_one, add_comm]
    exact add_le_add_right (Nat.floor_le (by positivity)) _
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ range m, B := by
      apply sum_le_sum
      intro k _
      apply hseg _ (filter_subset _ _)
      intro i hi j hj
      obtain ⟨hi, hfi⟩ := mem_filter.mp hi
      obtain ⟨hj, hfj⟩ := mem_filter.mp hj
      have hi' := hf i hi
      have hj' := hf j hj
      rw [hfi] at hi'
      rw [hfj] at hj'
      unfold v at hi' hj'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hB

variable {X : ℕ} {δ b c θ M C V L : ℝ} {α : ℕ → ℂ} {E : Finset ℤ}

def prodRow (X : ℕ) (δ : ℝ) : ℝ :=
  1 + 2 * gridScale X δ * (1 + log ((prodGrid X δ).card:ℝ))

theorem prodRow_pos (hQ : 0 < gridScale X δ) : 0 < prodRow X δ := by
  have hl : 0 ≤ log ((prodGrid X δ).card:ℝ) :=
    Real.log_nonneg (by exact_mod_cast prodGrid_pos X δ)
  unfold prodRow
  positivity

private theorem prod_gram_sample (hX : 1 ≤ (X:ℝ)) (hc' : 0 ≤ c)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹)
    (hV : 0 ≤ V) (hv : ∀ j ∈ E, V ≤ ‖samplePoly X δ b c α θ j‖) :
    V^2 * (E.card:ℝ)^2 ≤ M^2 * (1 + c * log (X:ℝ)) *
      ∑ i ∈ E, ∑ j ∈ E, ‖prodKernel X b c (gridArg X δ θ i - gridArg X δ θ j)‖ := by
  have ha (n : ℕ) (hn : n ∈ band X b c) :
      ‖α n‖^2 ≤ M^2 * (n:ℝ)⁻¹ * (n:ℝ)⁻¹ :=
    (pow_le_pow_left₀ (norm_nonneg _) (hα n hn) 2).trans_eq (by ring)
  have h := prod_gram_le E (band X b c)
    (fun i n => phase (gridArg X δ θ i * log (n:ℝ))) α
    (fun n => M^2 * (n:ℝ)⁻¹) (fun n => (n:ℝ)⁻¹) V hV
    (fun _ _ => by positivity) (fun _ _ => by positivity) ha hv
  simp_rw [← phase_sub, ← sub_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_mul_eq_div] at h
  rw [← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prod_band_harmonic hX hc') (sq_nonneg _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _))

private theorem prod_kernel_row (hX : 1 ≤ (X:ℝ)) (hQ : 0 < gridScale X δ)
    (hC : 0 < C)
    (hKer : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖prodKernel X b c v‖ ≤ C * (log (X:ℝ)/(1 + |v|) + √|v| / (X:ℝ)^b))
    (hE : E ⊆ prodGrid X δ) {i : ℤ} (hi : i ∈ E)
    (hseg : ∀ j ∈ E, |gridArg X δ θ i - gridArg X δ θ j| ≤ L) :
    (∑ j ∈ E, ‖prodKernel X b c (gridArg X δ θ i - gridArg X δ θ j)‖) ≤
      C * (log (X:ℝ) * prodRow X δ + E.card * (√L/(X:ℝ)^b)) := by
  have hl : 0 ≤ log (X:ℝ) := Real.log_nonneg hX
  have hpt (j : ℤ) (hj : j ∈ E) :
      ‖prodKernel X b c (gridArg X δ θ i - gridArg X δ θ j)‖ ≤
        C * (log (X:ℝ) * (1 + |gridArg X δ θ i - gridArg X δ θ j|)⁻¹ +
          √L/(X:ℝ)^b) := by
    apply (hKer _ (gridArg_diameter hQ (hE hi) (hE hj))).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [← div_eq_mul_inv]
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hseg j hj)) (by positivity))
  apply (sum_le_sum hpt).trans
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (prod_grid_row hQ hE hi) hl) le_rfl) hC.le

def prodCost (X : ℕ) (c M C : ℝ) := M^2 * (1 + c * log (X:ℝ)) * C

private theorem absorb_segment {s V D W N : ℝ} (hs : 0 ≤ s) (hD : 0 < D)
    (hW : 0 ≤ W) (hN : 0 < N)
    (h : V^2 * s^2 ≤ D * s * (W + s * (√((V^2 * N / (2*D))^2) / N))) :
    s * V^2 ≤ 2 * D * W := by
  rcases hs.eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_mul]
    positivity
  rw [Real.sqrt_sq (by positivity)] at h
  have heq : D * s * (W + s * (V^2 * N / (2*D) / N)) =
      D * s * W + V^2 * s^2 / 2 := by
    field_simp
  rw [heq] at h
  apply (mul_le_mul_iff_of_pos_right h₀).mp
  linarith

private theorem prod_segment_bound (hX : 1 ≤ (X:ℝ)) (hQ : 0 < gridScale X δ) (hc : 0 ≤ c)
    (hM : 0 < M) (hC : 0 < C)
    (hKer : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖prodKernel X b c v‖ ≤ C * (log (X:ℝ)/(1 + |v|) + √|v| / (X:ℝ)^b))
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹) (hE : E ⊆ prodGrid X δ)
    (hV : 0 ≤ V) (hv : ∀ j ∈ E, V ≤ ‖samplePoly X δ b c α θ j‖)
    (hseg : ∀ i ∈ E, ∀ j ∈ E, |gridArg X δ θ i - gridArg X δ θ j| ≤
      (V^2 * (X:ℝ)^b / (2 * prodCost X c M C))^2) :
    (E.card:ℝ) * V^2 ≤ 2 * prodCost X c M C * (log (X:ℝ) * prodRow X δ) := by
  have hX₀ : 0 < (X:ℝ) := by linarith
  have hW := Real.log_nonneg hX
  have hR := prodRow_pos hQ
  have hD : 0 < prodCost X c M C := by unfold prodCost; positivity
  apply absorb_segment (N:=(X:ℝ)^b) (by positivity) hD (by positivity) (by positivity)
  apply (prod_gram_sample hX hc hα hV hv).trans
  have hsum := sum_le_sum (s:=E) (fun i hi =>
    prod_kernel_row hX hQ hC hKer hE hi (hseg i hi))
  rw [sum_const, nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by unfold prodCost; ring)

private theorem segments_bound_aux {s V D W N T : ℝ} (hV : 0 < V) (hD : 0 < D)
    (hW : 0 ≤ W) (hN : 0 < N) (hT : 0 ≤ T)
    (h : s * V^2 ≤ (1 + 2*T/(V^2*N/(2*D))^2) * (2*D*W)) :
    s * V^6 ≤ 2*D*W * (1 + 8*D^2) * (V^4 + T/N^2) := by
  calc
    _ = s * V^2 * V^4 := by ring
    _ ≤ (1 + 2*T/(V^2*N/(2*D))^2) * (2*D*W) * V^4 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2*D*W * (V^4 + 8*D^2 * (T / N^2)) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_assoc (2*D*W)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [show 0 ≤ T/N^2 by positivity, show 0 ≤ D^2*V^4 by positivity]

def prodLevelCost (X : ℕ) (δ c M C : ℝ) :=
  2 * prodCost X c M C * (log (X:ℝ) * prodRow X δ) * (1 + 8 * (prodCost X c M C)^2)

theorem prod_level_second (hX : 1 ≤ (X:ℝ)) (hQ : 0 < gridScale X δ) (hc : 0 ≤ c)
    (hM : 0 < M) (hC : 0 < C)
    (hKer : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖prodKernel X b c v‖ ≤ C * (log (X:ℝ)/(1 + |v|) + √|v| / (X:ℝ)^b))
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹) (hE : E ⊆ prodGrid X δ)
    (hV : 0 < V) (hv : ∀ j ∈ E, V ≤ ‖samplePoly X δ b c α θ j‖) :
    (E.card:ℝ)*V^6 ≤ prodLevelCost X δ c M C *
      (V^4 + (X:ℝ)^(0.34:ℝ) / ((X:ℝ)^b)^2) := by
  have hX₀ : 0 < (X:ℝ) := by linarith
  have hW := Real.log_nonneg hX
  have hR := prodRow_pos hQ
  have hD : 0 < prodCost X c M C := by unfold prodCost; positivity
  apply segments_bound_aux hV hD (by positivity) (by positivity) (by positivity)
  apply prod_partition E (gridArg X δ θ) (θ:=θ) (by positivity) (by positivity) (by positivity)
  · intro i hi
    exact (gridArg_abs hQ (hE hi)).trans (by linarith [show 0 ≤ (X:ℝ)^(0.34:ℝ) by positivity])
  · intro S hS hseg
    exact prod_segment_bound hX hQ hc hM hC hKer hα (hS.trans hE) hV.le
      (fun j hj => hv j (hS hj)) hseg

end Erdos470.Elementary
end
end

/- ## ProdExponents -/
section

open Finset Real
noncomputable section
namespace Erdos470.Elementary

private theorem ratio_rpow_le {x s r t : ℝ} (hx : 1 ≤ x)
    (h : s ^ r ≤ (x ^ (0.25:ℝ)) ^ r) (he : (0.25:ℝ)*r + t ≤ 0) :
    s ^ r * x ^ t ≤ 1 := by
  have hx' : 0 < x := by linarith
  calc
    _ ≤ (x ^ (0.25:ℝ)) ^ r * x ^ t := mul_le_mul_of_nonneg_right h (by positivity)
    _ = x ^ ((0.25:ℝ)*r+t) := by rw [Real.rpow_add hx', Real.rpow_mul hx'.le]
    _ ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hx he).trans_eq (Real.rpow_zero _)

private theorem factor_power {s : ℝ} (hs : 1 ≤ s) (B V : ℝ) (m : ℕ) :
    (s ^ B * V)^m = s ^ (B*(m:ℝ) - 1) * (s * V^m) := by
  have hs' : 0 < s := by linarith
  rw [mul_pow, Real.rpow_sub hs', Real.rpow_mul_natCast hs'.le, Real.rpow_one]
  field_simp

private theorem rank_large {x s b V P : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) (hP : 0 ≤ P) (h : x^(0.25:ℝ) ≤ s)
    (h₂ : s * V^2 ≤ P * (1 + x^(0.34:ℝ)/x^b)) :
    (s ^ ((1.01:ℝ)*b) * V)^2 ≤ 2*P := by
  have hx' : 0 < x := by linarith
  have hs' : 0 < s := by linarith
  let r : ℝ := 1.01*b*2 - 1
  have hr : r ≤ 0 := by unfold r; linarith
  have he : (0.25:ℝ)*r + (0.34 - b) ≤ 0 := by unfold r; linarith
  have h₁ : s^r ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hs hr).trans_eq (Real.rpow_zero _)
  have h₃ := ratio_rpow_le hx (Real.rpow_le_rpow_of_nonpos (by positivity) h hr) he
  rw [Real.rpow_sub hx'] at h₃
  rw [factor_power hs]
  push_cast
  change s ^ r * _ ≤ _
  apply (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hP]

private theorem rank_small {x s b V P : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) (hP : 0 ≤ P) (h : s ≤ x^(0.25:ℝ))
    (h₆ : s * V^6 ≤ P * (V^4 + x^(0.34:ℝ)/(x^b)^2)) :
    (s ^ ((1.01:ℝ)*b) * V)^6 ≤ P * ((s ^ ((1.01:ℝ)*b) * V)^4 + 1) := by
  have hx' : 0 < x := by linarith
  have hs' : 0 < s := by linarith
  let r : ℝ := 1.01*b*6 - 1
  have hr : 0 ≤ r := by unfold r; linarith
  have he : (0.25:ℝ)*r + (0.34 - b*2) ≤ 0 := by unfold r; linarith
  have h₁ : s^r * V^4 ≤ (s ^ ((1.01:ℝ)*b) * V)^4 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hs'.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hs (by unfold r; push_cast; linarith)) (by positivity)
  have h₃ := ratio_rpow_le hx (Real.rpow_le_rpow hs'.le h hr) he
  rw [Real.rpow_sub hx', show b * 2 = b * ((2:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast hx'.le] at h₃
  rw [factor_power hs _ _ 6]
  push_cast
  change s ^ r * _ ≤ _
  apply (mul_le_mul_of_nonneg_left h₆ (by positivity)).trans
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hP

private theorem prod_rank_power {x s b V P : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) (hP : 1 ≤ P)
    (h₂ : s * V^2 ≤ P * (1 + x^(0.34:ℝ)/x^b))
    (h₆ : s * V^6 ≤ P * (V^4 + x^(0.34:ℝ)/(x^b)^2)) :
    s ^ ((1.01:ℝ)*b) * V ≤ 2*P := by
  have hp : 0 ≤ P := by linarith
  let y := s ^ ((1.01:ℝ)*b) * V
  change y ≤ _
  by_cases hy : y ≤ 1
  · linarith
  have hy₁ := not_le.mp hy
  have hy₂ : y ≤ y^2 := by nlinarith
  rcases le_total (x^(0.25:ℝ)) s with h | h
  · exact hy₂.trans (rank_large hx hs hb hb' hp h h₂)
  · have hh : y^6 ≤ P * (y^4 + 1) := rank_small hx hs hb hb' hp h h₆
    have h₄ : 1 ≤ y^4 := one_le_pow₀ hy₁.le
    apply hy₂.trans
    apply (mul_le_mul_iff_of_pos_right (show 0 < y^4 by positivity)).mp
    nlinarith [mul_le_mul_of_nonneg_left h₄ hp]

theorem prod_rank_le {m : ℕ} {x s a t P : ℝ} (hm : 0 < m) (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hb : 0.2 ≤ m*a) (hb' : m*a ≤ 0.4) (hP : 1 ≤ P)
    (h₂ : s * (t^m)^2 ≤ P * (1 + x^(0.34:ℝ)/x^((m:ℝ)*a)))
    (h₆ : s * (t^m)^6 ≤ P * ((t^m)^4 + x^(0.34:ℝ)/(x^((m:ℝ)*a))^2)) :
    s ^ ((1.01:ℝ)*a) * t ≤ 2*P := by
  have h := prod_rank_power hx hs hb hb' hP h₂ h₆
  have hs₀ : 0 ≤ s := by linarith
  rw [show (1.01:ℝ) * (m*a) = 1.01*a*m by ring, Real.rpow_mul_natCast hs₀, ← mul_pow] at h
  by_cases ht : s ^ ((1.01:ℝ)*a) * t ≤ 1
  · linarith
  · exact (le_self_pow₀ (not_le.mp ht).le hm.ne').trans h

end Erdos470.Elementary
end
end

/- ## ProdSlow -/
section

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

theorem prod_scale_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun X : ℕ => gridScale X δ) atTop atTop :=
  prod_nat_log_atTop.const_mul_atTop (by positivity)

namespace ProdSlow

variable {f g : ℕ → ℝ}

theorem bound (hf : ProdSlow f) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℕ in atTop, f X ≤ (X:ℝ)^r :=
  (hf r hr).mono fun _ h => (le_abs_self _).trans h

theorem mono (hf : ProdSlow f) (hg : ∀ᶠ X : ℕ in atTop, |g X| ≤ |f X|) : ProdSlow g := by
  intro r hr
  filter_upwards [hf r hr, hg] with X h₁ h₂
  exact h₂.trans h₁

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

theorem pow (hf : ProdSlow f) (m : ℕ) : ProdSlow (fun X => (f X)^m) := by
  induction m with
  | zero => simpa only [pow_zero] using const 1
  | succ m ih => simp_rw [pow_succ]; exact ih.mul hf

theorem neg_power_bound (hf : ProdSlow f) {κ ε : ℝ} (hκ : 0 < κ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, f X * (X:ℝ)^(-κ) ≤ ε := by
  have h : Tendsto (fun X : ℕ => (X:ℝ)^(-(κ/2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (half_pos hκ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hf.bound (half_pos hκ), h.eventually_le_const he, eventually_ge_atTop 1]
    with X h₁ h₂ hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
    (by rw [← Real.rpow_add hx, show κ/2 + -κ = -(κ/2) by ring]; exact h₂)

theorem scale (δ : ℝ) : ProdSlow (fun X => gridScale X δ) :=
  (const _).mul logarithm

theorem grid_card_eventually_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ((prodGrid X δ).card:ℝ) ≤ X := by
  filter_upwards [((scale δ).add (const 1)).bound (show (0:ℝ) < 0.66 by norm_num),
    (prod_scale_atTop hδ).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with X h₁ h₂ hX
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx' : 0 < (X:ℝ) := by linarith
  have hQ : 0 < gridScale X δ := by linarith
  calc
    _ ≤ gridScale X δ * (X:ℝ)^(0.34:ℝ) + 1 := prodGrid_size hQ
    _ ≤ (gridScale X δ + 1) * (X:ℝ)^(0.34:ℝ) := by
      linarith [Real.one_le_rpow hx (show (0:ℝ) ≤ 0.34 by norm_num)]
    _ ≤ (X:ℝ)^(0.66:ℝ) * (X:ℝ)^(0.34:ℝ) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by rw [← Real.rpow_add hx']; norm_num

theorem grid_log {δ : ℝ} (hδ : 0 < δ) :
    ProdSlow (fun X => log ((prodGrid X δ).card:ℝ)) := by
  apply logarithm.mono
  filter_upwards [grid_card_eventually_le hδ] with X hX
  have hg : 1 ≤ ((prodGrid X δ).card:ℝ) := by exact_mod_cast prodGrid_pos X δ
  rw [abs_of_nonneg (Real.log_nonneg hg)]
  exact (Real.log_le_log (by linarith) hX).trans (le_abs_self _)

theorem row {δ : ℝ} (hδ : 0 < δ) : ProdSlow (fun X => prodRow X δ) :=
  (const 1).add (((const 2).mul (scale δ)).mul ((const 1).add (grid_log hδ)))

theorem cost (c M C : ℝ) : ProdSlow (fun X => prodCost X c M C) :=
  ((const (M^2)).mul ((const 1).add ((const c).mul logarithm))).mul (const C)

theorem levelCost {δ : ℝ} (hδ : 0 < δ) (c M C : ℝ) :
    ProdSlow (fun X => prodLevelCost X δ c M C) :=
  (((const 2).mul (cost c M C)).mul (logarithm.mul (row hδ))).mul
    ((const 1).add ((const 8).mul ((cost c M C).pow 2)))

end ProdSlow
end Erdos470.Elementary
end
end

/- ## ProdWeak -/
section

open Real Finset Filter
noncomputable section
namespace Erdos470.Elementary

variable {X m : ℕ} {δ a b c M C : ℝ} {ξ : ℕ → ℂ}

theorem prod_choose_power (ha : 0 < a) (ha' : a ≤ 0.4) :
    ∃ m : ℕ, 0 < m ∧ 0.2 ≤ (m:ℝ)*a ∧ (m:ℝ)*a ≤ 0.4 := by
  let m := ⌈(0.2:ℝ)/a⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  refine ⟨m, hm, (div_le_iff₀ ha).mp (Nat.le_ceil _), ?_⟩
  rcases le_total 0.2 a with h | h
  · have h₁ : m ≤ 1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_one, div_le_iff₀ ha, one_mul]
      exact h)
    have h₂ : m = 1 := by omega
    simpa [h₂] using ha'
  · have h₁ : (m:ℝ) < 0.2/a + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ := mul_lt_mul_of_pos_right h₁ ha
    rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at h₂
    linarith

private theorem prod_power_grid_bound (hX : 1 ≤ (X:ℝ)) (hδ : 0 < δ)
    (ha : δ ≤ a) (hb' : b ≤ 0.4) (hm : 0 < m) (hma : (m:ℝ)*a ≤ 0.4) :
    (m:ℝ)*b * log (X:ℝ) ≤ gridScale X δ / 2 := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : (m:ℝ)*δ ≤ 0.4 := (mul_le_mul_of_nonneg_left ha hm₀.le).trans hma
  have hc : (m:ℝ)*b ≤ (10 / δ) / 2 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left hb' (mul_nonneg hm₀.le hδ.le)]
  exact (mul_le_mul_of_nonneg_right hc (Real.log_nonneg hX)).trans_eq
    (by unfold gridScale; ring)

private def weakCost (X : ℕ) (δ c M C : ℝ) : ℝ :=
  1 + 2 * M^2 * gridScale X δ * (1 + c * log (X:ℝ))^2 + prodLevelCost X δ c M C

private theorem weakCost_slow (hδ : 0 < δ) (c M C : ℝ) :
    ProdSlow (fun X => 2 * weakCost X δ c M C) := by
  open ProdSlow in
  exact (const 2).mul (((const 1).add (((const (2*M^2)).mul (scale δ)).mul
    (((const 1).add ((const c).mul logarithm)).pow 2))).add (levelCost hδ c M C))

private theorem prod_level_rank (hX : 1 ≤ (X:ℝ)) (hQ : 1 ≤ gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2) (hc' : 0 ≤ c)
    (hM : 0 < M) (hC : 0 < C) (hm : 0 < m) (hb : 0.2 ≤ (m:ℝ)*a) (hb' : (m:ℝ)*a ≤ 0.4)
    (hKer : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖prodKernel X (m*a) c v‖ ≤ C * (log (X:ℝ)/(1 + |v|) + √|v| / (X:ℝ)^(m*a)))
    {α : ℕ → ℂ} (hα : ∀ n ∈ band X (m*a) c, ‖α n‖ ≤ M * (n:ℝ)⁻¹)
    {θ : ℝ} (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (heq : ∀ j, f j ^ m = ‖samplePoly X δ (m*a) c α θ j‖)
    {j : ℤ} (hj : j ∈ prodGrid X δ) :
    (levelCount (prodGrid X δ) f j : ℝ) ^ ((1.01:ℝ) * a) * f j ≤
      2 * weakCost X δ c M C := by
  have hQ₀ : 0 < gridScale X δ := by linarith
  have hW := Real.log_nonneg hX
  have hR := prodRow_pos hQ₀
  have hD : 0 < prodCost X c M C := by unfold prodCost; positivity
  have hL : 0 ≤ prodLevelCost X δ c M C := by unfold prodLevelCost; positivity
  have hF : 0 ≤ 2 * M^2 * gridScale X δ * (1 + c * log (X:ℝ))^2 := by positivity
  have hp : 1 ≤ weakCost X δ c M C := by unfold weakCost; linarith
  rcases (hf j).eq_or_lt with hz|hz
  · rw [← hz, mul_zero]
    linarith
  let E := (prodGrid X δ).filter fun i => f j ≤ f i
  have hE : E ⊆ prodGrid X δ := filter_subset _ _
  have hV : 0 < f j ^ m := by positivity
  have hv i (hi : i ∈ E) : f j ^ m ≤ ‖samplePoly X δ (m*a) c α θ i‖ := by
    rw [← heq]
    exact pow_le_pow_left₀ hz.le (mem_filter.mp hi).2 _
  apply prod_rank_le hm hX (levelCount_ge_one _ _ hj) hb hb' hp
  · exact (prod_level_first hX hQ hc hc' hM.le hα hE hV.le hv).trans
      (mul_le_mul_of_nonneg_right (by unfold weakCost; linarith) (by positivity))
  · exact (prod_level_second hX hQ₀ hc' hM hC hKer hα hE hV hv).trans
      (mul_le_mul_of_nonneg_right (by unfold weakCost; linarith) (by positivity))

theorem gridPoly_rank (hδ : 0 < δ) (ha : δ ≤ a) (hab : a < b) (hb : b ≤ 0.4)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (hKernel : ∀ B c : ℝ, 0.2 ≤ B → B ≤ 0.4 → B ≤ c → HasProdKernel B c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, ∀ j ∈ prodGrid X δ,
      (levelCount (prodGrid X δ) (fun i => ‖gridPoly X δ a b ξ θ i‖) j : ℝ) ^
      ((1.01:ℝ)*a) * ‖gridPoly X δ a b ξ θ j‖ ≤ (X:ℝ)^ε := by
  obtain ⟨m,hm,hm₁,hm₂⟩ := prod_choose_power (hδ.trans_le ha) (hab.le.trans hb)
  have hmc : (m:ℝ)*a ≤ m*b := mul_le_mul_of_nonneg_left hab.le (by positivity)
  obtain ⟨C,hC,hKer⟩ := hKernel _ _ hm₁ hm₂ hmc
  let A : Fin m → ℝ := fun _ => a
  let B : Fin m → ℝ := fun _ => b
  let χ : Fin m → ℕ → ℂ := fun _ => ξ
  obtain ⟨M,hM,hα⟩ := boxCoeff_bound hδ A B (ξ:=χ) (fun _ => hξ)
  have hM' : 0 < M := by linarith
  have hc' : 0 ≤ (m:ℝ)*b := by linarith
  filter_upwards [eventually_ge_atTop 2, hKer, (weakCost_slow hδ (m*b) M C).bound he,
    (prod_scale_atTop hδ).eventually (eventually_ge_atTop 1)] with X hX hKer' hcost hQ
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx' : 0 < X := by omega
  let α (n : ℕ) := boxCoeff X δ A B χ n / n
  have hα' (n : ℕ) (hn : n ∈ band X (m*a) (m*b)) : ‖α n‖ ≤ M * (n:ℝ)⁻¹ := by
    have h₁ : ‖boxCoeff X δ A B χ n‖ ≤ M := hα X hX n (by simpa [A,B] using hn)
    unfold α
    rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  intro θ j hj
  have heq (i : ℤ) : ‖gridPoly X δ a b ξ θ i‖ ^ m =
      ‖samplePoly X δ (m*a) (m*b) α θ i‖ := by
    rw [gridPoly, ← norm_pow, harmonic_pow_eq m hm hx']
    rfl
  exact (prod_level_rank hx hQ (prod_power_grid_bound hx hδ ha hb hm hm₂) hc' hM' hC
    hm hm₁ hm₂ hKer' hα' _ (fun _ => norm_nonneg _) heq hj).trans hcost

end Erdos470.Elementary
end
end

/- ## ProdCombine -/
section

open Finset Real
noncomputable section
namespace Erdos470.Elementary

variable {k : ℕ} {S E : Finset ℤ} {f : Fin k → ℤ → ℝ} {B U τ : ℝ}

private theorem prod_le_cube_sum (hk : 3 ≤ k) (hB : 1 ≤ B)
    (hf : ∀ i j, 0 ≤ f i j) {j : ℤ} (h : ∀ i, f i j ≤ B) :
    (∏ i, f i j) ≤ B^k * ∑ i, f i j ^ 3 := by
  have hk' : 0 < k := by omega
  have hB' : 0 ≤ B := by linarith
  obtain ⟨i, hi, hmax⟩ := univ.exists_max_image (fun i => f i j)
    ⟨⟨0,hk'⟩, mem_univ _⟩
  have h₃ : 0 ≤ f i j ^ 3 := pow_nonneg (hf i j) _
  calc
    _ ≤ ∏ _ : Fin k, f i j := prod_le_prod (fun l _ => hf l j) hmax
    _ = (f i j)^(k-3) * f i j^3 := by rw [← pow_add, Nat.sub_add_cancel hk]; simp
    _ ≤ _ := mul_le_mul
      ((pow_le_pow_left₀ (hf i j) (h i) _).trans (pow_le_pow_right₀ hB (Nat.sub_le _ _)))
      (single_le_sum (f:=fun l => f l j ^ 3) (fun l _ => pow_nonneg (hf l j) _) hi)
      h₃ (by positivity)

private theorem prod_le_small (hB : 1 ≤ B) (hf : ∀ i j, 0 ≤ f i j)
    {j : ℤ} (h : ∀ i, f i j ≤ B) (hsmall : ¬∀ i, τ ≤ f i j) :
    (∏ i, f i j) ≤ B^k * τ := by
  have hB' : 0 ≤ B := by linarith
  obtain ⟨i, hi⟩ := not_forall.mp hsmall
  have h₁ : (∏ l ∈ univ.erase i, f l j) ≤ B^k := by
    calc
      _ ≤ ∏ _ ∈ univ.erase i, B := prod_le_prod (fun l _ => hf l j) (fun l _ => h l)
      _ ≤ _ := by
        rw [prod_const]
        exact pow_le_pow_right₀ hB (by simp)
  rw [← prod_erase_mul _ _ (mem_univ i)]
  exact mul_le_mul h₁ (not_le.mp hi).le (hf i j) (by positivity)

private theorem prod_large_bound (hk : 3 ≤ k) (hB : 1 ≤ B) (hf : ∀ i j, 0 ≤ f i j)
    (h : ∀ i j, j ∈ E → f i j ≤ B)
    (hl : ∀ i, (∑ j ∈ E with τ ≤ f i j, f i j ^ 3) ≤ U) :
    (∑ j ∈ E with ∀ i, τ ≤ f i j, ∏ i, f i j) ≤ B^k * (k*U) := by
  have hB' : 0 ≤ B := by linarith
  let T := E.filter fun j => ∀ i, τ ≤ f i j
  calc
    _ ≤ ∑ j ∈ T, B^k * ∑ i, f i j ^ 3 :=
      sum_le_sum fun j hj => prod_le_cube_sum hk hB hf (fun i => h i j (mem_filter.mp hj).1)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ _ : Fin k, U := by
          apply sum_le_sum
          intro i _
          apply le_trans _ (hl i)
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => pow_nonneg (hf i j) _)
          intro j hj
          exact mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2 i⟩
        _ = _ := by simp

private theorem prod_point_bound {g : ℤ → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hB : 1 ≤ B) (hτ : τ ≤ 1)
    (h : (∑ j ∈ S with τ ≤ g j, g j ^ 3) ≤ B) {j : ℤ} (hj : j ∈ S) :
    g j ≤ B := by
  by_cases h₁ : g j ≤ 1
  · exact h₁.trans hB
  have hp := (not_le.mp h₁).le
  have hj' : j ∈ S.filter (fun j => τ ≤ g j) := mem_filter.mpr ⟨hj, hτ.trans hp⟩
  exact (le_self_pow₀ hp (by decide : (3:ℕ) ≠ 0)).trans
    ((single_le_sum (f:=fun j => g j^3) (fun _ _ => pow_nonneg (hg _) _) hj').trans h)

theorem prod_combined_bound {a : Fin k → ℝ} {M : ℝ} (hk : 3 ≤ k) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hf : ∀ i j, 0 ≤ f i j)
    (ha : ∀ i, 0 ≤ a i) (hA : 0.998 ≤ ∑ i, a i)
    (hweak : ∀ i j, j ∈ S → (levelCount S (f i) j : ℝ) ^ ((1.01:ℝ) * a i) * f i j ≤ M)
    (hbig : ∀ i, (∑ j ∈ S with τ ≤ f i j, f i j ^ 3) ≤ B)
    (hE : E ⊆ S) (hl : ∀ i, (∑ j ∈ E with τ ≤ f i j, f i j ^ 3) ≤ U) :
    (∑ j ∈ E, ∏ i, f i j) ≤
      B^k * (k*U) + M^k * (B^k * τ) ^ (0.001:ℝ) * (k * (1 + log (S.card:ℝ))) := by
  have hB' : 0 ≤ B := by linarith
  have h i j (hj : j ∈ E) := prod_point_bound (hf i) hB hτ' (hbig i) (hE hj)
  rw [← sum_filter_add_sum_filter_not E (fun j => ∀ i, τ ≤ f i j)]
  apply add_le_add (prod_large_bound hk hB hf h hl)
  apply sum_prod_of_levelCount ((filter_subset _ _).trans hE) (by omega) f a hM
    (by positivity) hf ha hA hweak
  intro j hj
  obtain ⟨hj,hsmall⟩ := mem_filter.mp hj
  exact prod_le_small hB hf (fun i => h i j hj) hsmall

end Erdos470.Elementary
end
end

/- ## ProdMean -/
section

open Filter Finset Real
noncomputable section
namespace Erdos470.Elementary

variable {k : ℕ} {δ : ℝ} {a b : Fin k → ℝ} {ξ : Fin k → ℕ → ℂ}

private def prodAbs (X : ℕ) (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ)
    (θ : ℝ) (i : Fin k) (j : ℤ) :=
  ‖gridPoly X δ (a i) (b i) (ξ i) θ j‖

private theorem prod_common_large (hk : 0 < k)
    (hlarge : ∀ i, HasProdLarge δ (a i) (b i) (ξ i)) :
    ∃ κ B : ℝ, 0 < κ ∧ 1 ≤ B ∧
      (∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 → ∀ i : Fin k,
        (∑ j ∈ prodGrid X δ with (X:ℝ)^(-κ) ≤ prodAbs X δ a b ξ θ i j,
          prodAbs X δ a b ξ θ i j ^ 3) ≤ B) ∧
      (∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
        ∀ i : Fin k, (∑ j ∈ (prodGrid X δ).filter (fun j => t ≤ |gridArg X δ θ j|)
          with (X:ℝ)^(-κ) ≤ prodAbs X δ a b ξ θ i j, prodAbs X δ a b ξ θ i j ^ 3) ≤ ε) := by
  unfold HasProdLarge at hlarge
  choose κ C hκ hC hbig hoff using hlarge
  obtain ⟨i₀, _, hmin⟩ := univ.exists_min_image κ ⟨⟨0,hk⟩, mem_univ _⟩
  obtain ⟨i₁, _, hmax⟩ := univ.exists_max_image C ⟨⟨0,hk⟩, mem_univ _⟩
  have hthreshold {X : ℕ} (hX : 1 ≤ X) (i : Fin k) :
      (X:ℝ)^(-(κ i)) ≤ (X:ℝ)^(-(κ i₀)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (neg_le_neg (hmin _ (mem_univ i)))
  refine ⟨κ i₀, C i₁ + 1, hκ i₀, by linarith [hC i₁], ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, eventually_all.mpr hbig] with X hX h
    intro θ hθ i
    apply le_trans _ ((h i θ hθ).trans ((hmax i (mem_univ _)).trans (by linarith)))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (norm_nonneg _) _)
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,(hthreshold hX i).trans hj'⟩
  · intro t ε ht he
    filter_upwards [eventually_ge_atTop 1, eventually_all.mpr (fun i => hoff i t ε ht he)]
      with X hX h
    intro θ hθ i
    apply le_trans _ (h i θ hθ)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (norm_nonneg _) _)
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hj,hjt⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,(hthreshold hX i).trans hj',hjt⟩

private theorem prod_small_cost (hk : 0 < k) (hδ : 0 < δ)
    {B κ : ℝ} (hB : 1 ≤ B) (hκ : 0 < κ) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ((X:ℝ)^r)^k * (B^k * (X:ℝ)^(-κ))^(0.001:ℝ) *
      ((k:ℝ) * (1 + log ((prodGrid X δ).card:ℝ))) ≤ ε := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hB' : 0 ≤ B := by linarith
  let r := κ * 0.0005 / k
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, ?_⟩
  intro ε he
  have hs : ProdSlow (fun X => (B^k)^(0.001:ℝ) *
      ((k:ℝ) * (1 + log ((prodGrid X δ).card:ℝ)))) :=
    (ProdSlow.const _).mul ((ProdSlow.const _).mul
      ((ProdSlow.const _).add (ProdSlow.grid_log hδ)))
  filter_upwards [eventually_ge_atTop 1,
    hs.neg_power_bound (show 0 < κ * 0.0005 by positivity) he] with X hX h
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hexp : -(κ * 0.0005) = r*k + -κ * 0.001 := by
    unfold r
    rw [div_mul_cancel₀ _ hk'.ne']
    ring
  rw [hexp, Real.rpow_add hx, Real.rpow_mul_natCast hx.le,
    Real.rpow_mul hx.le (-κ)] at h
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact le_trans (le_of_eq (by ring)) h

theorem hasProdMean (hk : 3 ≤ k) (hδ : 0 < δ)
    (ha : ∀ i, δ ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ 0.4)
    (hA : 0.998 ≤ ∑ i, a i) (hξ : ∀ i n, ‖ξ i n‖ ≤ 1)
    (hKer : ∀ B c : ℝ, 0.2 ≤ B → B ≤ 0.4 → B ≤ c → HasProdKernel B c)
    (hLarge : ∀ i, HasProdLarge δ (a i) (b i) (ξ i)) : HasProdMean δ a b ξ := by
  have hk' : 0 < k := by omega
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk'
  have ha₀ (i) : 0 ≤ a i := hδ.le.trans (ha i)
  obtain ⟨κ,B,hκ,hB,hbig,hoff⟩ := prod_common_large hk' hLarge
  have hB₀ : 0 < B := by linarith
  obtain ⟨r,hr,hcost⟩ := prod_small_cost hk' hδ hB hκ
  have hweak := eventually_all.mpr (fun i =>
    gridPoly_rank hδ (ha i) (hab i) (hb i) (hξ i) hKer hr)
  have haux (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
        ∀ E ⊆ prodGrid X δ, ∀ U : ℝ,
        (∀ i, (∑ j ∈ E with (X:ℝ)^(-κ) ≤ prodAbs X δ a b ξ θ i j,
          prodAbs X δ a b ξ θ i j ^ 3) ≤ U) →
        (∑ j ∈ E, ∏ i, prodAbs X δ a b ξ θ i j) ≤ B^k * (k*U) + ε := by
    filter_upwards [eventually_ge_atTop 1, hweak, hbig, hcost ε he] with X hX hw hB' hc
    intro θ hθ E hE U hU
    have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
    have ht : (X:ℝ)^(-κ) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hx (neg_nonpos.mpr hκ.le)).trans_eq
        (Real.rpow_zero _)
    exact (prod_combined_bound hk hB (Real.one_le_rpow hx hr.le) (by positivity) ht
      (f:=prodAbs X δ a b ξ θ) (fun _ _ => norm_nonneg _) ha₀ hA
      (fun i => hw i θ) (hB' θ hθ) hE hU).trans (add_le_add le_rfl hc)
  constructor
  · refine ⟨B^k * (k*B) + 1, by positivity, ?_⟩
    filter_upwards [haux 1 one_pos, hbig] with X h hB'
    intro θ hθ
    exact h θ hθ _ (Subset.refl _) B (hB' θ hθ)
  · intro t ε ht he
    let U := ε/2 / (B^k*k)
    have hU : 0 < U := by unfold U; positivity
    filter_upwards [haux (ε/2) (half_pos he), hoff t U ht hU] with X h h'
    intro θ hθ
    apply (h θ hθ _ (filter_subset _ _) U (h' θ hθ)).trans_eq
    unfold U
    field_simp
    ring

end Erdos470.Elementary
end
end

/- ## ProdMesh -/
section

open Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def logMesh (X : ℕ) : Finset ℤ := Icc (-(X:ℤ)) X
def meshSize (X : ℕ) := 2 * (X:ℝ) + 1
def meshStep (X : ℕ) (δ : ℝ) := gridScale X δ / meshSize X
def gridFreq (X : ℕ) (δ : ℝ) (j : ℤ) := (j:ℝ) / gridScale X δ

def fejerShape (L : ℕ) (t : ℝ) : ℝ :=
  ‖∑ l ∈ range L, phase ((l:ℝ) * t)‖^2

def fejerMass (X : ℕ) (δ x : ℝ) (i : ℤ) : ℝ :=
  fejerShape (gridRadius X δ) (x/gridScale X δ - (i:ℝ)/meshSize X) /
    ((gridRadius X δ:ℝ) * meshSize X)

private def fejerPair (L : ℕ) (j : ℤ) : Finset (ℕ × ℕ) :=
  (range L ×ˢ range L).filter (fun p => (p.1:ℤ) - p.2 = j)

def triWeight (L : ℕ) (j : ℤ) : ℝ := (fejerPair L j).card / (L:ℝ)

def meshSupport (X : ℕ) (δ Y d e : ℝ) : Finset ℤ :=
  (logMesh X).filter fun i => d / Y < meshStep X δ * i ∧ meshStep X δ * i ≤ e / Y

def smoothTest (X : ℕ) (δ Y d e x : ℝ) : ℝ :=
  Y * ∑ i ∈ meshSupport X δ Y d e, fejerMass X δ x i

def sharpFreq (X : ℕ) (δ Y d e : ℝ) (j : ℤ) : ℂ :=
  ((meshStep X δ * Y : ℝ) : ℂ) *
    ∑ i ∈ meshSupport X δ Y d e, phase ((i:ℝ) * (-(j:ℝ)/meshSize X))

variable {X L : ℕ} {δ Y d e x t : ℝ} {i j : ℤ}

theorem logMesh_card (X : ℕ) : ((logMesh X).card:ℝ) = meshSize X := by
  have h : (logMesh X).card = 2*X + 1 := by rw [logMesh, Int.card_Icc]; omega
  rw [h, meshSize]
  push_cast
  rfl

theorem meshSize_pos (X : ℕ) : 0 < meshSize X := by unfold meshSize; positivity

theorem meshSize_ge_one (X : ℕ) : 1 ≤ meshSize X :=
  le_add_of_nonneg_left (by positivity)

theorem meshStep_pos (hQ : 0 < gridScale X δ) : 0 < meshStep X δ :=
  div_pos hQ (meshSize_pos X)

theorem logMesh_abs (hi : i ∈ logMesh X) : |(i:ℝ)| ≤ X := by
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  exact abs_le.mpr ⟨by exact_mod_cast hi₁, by exact_mod_cast hi₂⟩

theorem grid_index_abs (hL : gridRadius X δ ≤ X) (hj : j ∈ prodGrid X δ) :
    |-(j:ℝ) / meshSize X| ≤ 1/2 := by
  have h₁ : |(j:ℝ)| ≤ gridRadius X δ := logMesh_abs hj
  have h₂ : (gridRadius X δ:ℝ) ≤ X := by exact_mod_cast hL
  rw [abs_div, abs_neg, abs_of_pos (meshSize_pos X), div_le_iff₀ (meshSize_pos X),
    meshSize]
  linarith

theorem fejerMass_nonneg (X : ℕ) (δ x : ℝ) (i : ℤ) : 0 ≤ fejerMass X δ x i := by
  unfold fejerMass fejerShape meshSize
  positivity

theorem triWeight_nonneg (L : ℕ) (j : ℤ) : 0 ≤ triWeight L j := by
  unfold triWeight
  positivity

theorem triWeight_le_one (hL : 0 < L) (j : ℤ) : triWeight L j ≤ 1 := by
  have hcard : (fejerPair L j).card ≤ (range L).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq heq
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      exact Prod.ext heq (by omega)
  rw [triWeight, div_le_iff₀ (show 0 < (L:ℝ) by positivity), one_mul]
  rw [card_range] at hcard
  exact_mod_cast hcard

theorem triWeight_zero (hL : 0 < L) : triWeight L 0 = 1 := by
  have hcard : (fejerPair L 0).card = (range L).card := by
    refine card_bij' (fun p _ => p.1) (fun l _ => (l,l)) ?_ ?_ ?_ ?_
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro l hl
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hl,hl⟩, sub_self _⟩
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      exact Prod.ext rfl (by dsimp; omega)
    · exact fun _ _ => rfl
  rw [triWeight, hcard, card_range, div_self (by positivity)]

theorem prod_phase_int (j : ℤ) : phase (j:ℝ) = 1 := by
  rw [phase, Complex.ofReal_intCast, mul_comm _ (j:ℂ), Complex.exp_int_mul_two_pi_mul_I]

private theorem mesh_orthogonal (hL : gridRadius X δ ≤ X) (hj : j ∈ prodGrid X δ)
    (hj' : j ≠ 0) :
    (∑ i ∈ logMesh X, phase ((i:ℝ) * (-(j:ℝ)/meshSize X))) = 0 := by
  let t := -(j:ℝ) / meshSize X
  have hd := meshSize_pos X
  have ht : 0 < |t| := abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr
    (Int.cast_ne_zero.mpr hj')) hd.ne')
  have hne : phase t - 1 ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by positivity) (le_norm_phase_sub_one (grid_index_abs hL hj)))
  apply (mul_eq_zero.mp (show (∑ i ∈ logMesh X, phase ((i:ℝ)*t)) * (phase t - 1) = 0
    from ?_)).resolve_right hne
  rw [logMesh, prod_geometric_id]
  have hD : (((X:ℤ) + 1 - -(X:ℤ)).toNat:ℝ) = meshSize X := by
    simpa only [logMesh, Int.card_Icc] using logMesh_card X
  have heq : ((↑(-(X:ℤ)):ℝ) + meshSize X) * t =
      (↑(-(X:ℤ)):ℝ) * t + ((-j:ℤ):ℝ) := by
    rw [add_mul, Int.cast_neg j]
    unfold t
    rw [mul_div_cancel₀ _ hd.ne']
  rw [hD, heq, phase_add, prod_phase_int, mul_one, sub_self]

private theorem shape_eq_pairs (L : ℕ) (t : ℝ) :
    (fejerShape L t : ℂ) =
      ∑ p ∈ range L ×ˢ range L, phase ((((p.1:ℤ)-p.2:ℤ):ℝ)*t) := by
  rw [fejerShape, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro m _
  rw [← phase_sub]
  congr 1
  push_cast
  ring

private theorem shape_eq_freq (X : ℕ) (δ t : ℝ) :
    (fejerShape (gridRadius X δ) t : ℂ) =
      ∑ j ∈ prodGrid X δ, ((fejerPair (gridRadius X δ) j).card:ℂ) * phase ((j:ℝ)*t) := by
  let L := gridRadius X δ
  let g (p : ℕ × ℕ) := (p.1:ℤ)-p.2
  have hm (p : ℕ × ℕ) (hp : p ∈ range L ×ˢ range L) : g p ∈ prodGrid X δ := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    rw [mem_range] at h₁ h₂
    rw [prodGrid_mem]
    change -(L:ℤ) ≤ g p ∧ g p ≤ (L:ℤ)
    unfold g
    constructor <;> omega
  rw [shape_eq_pairs, ← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j _
  change (∑ p ∈ fejerPair L j, phase ((g p:ℝ) * t)) = _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun p hp => by rw [show g p = j from (mem_filter.mp hp).2]

theorem fejerMass_eq (X : ℕ) (δ x : ℝ) (i : ℤ) :
    (fejerMass X δ x i : ℂ) =
      ∑ j ∈ prodGrid X δ, (triWeight (gridRadius X δ) j : ℂ) / (meshSize X : ℂ) *
        phase (gridFreq X δ j * x) * phase ((i:ℝ) * (-(j:ℝ)/meshSize X)) := by
  rw [fejerMass, Complex.ofReal_div, shape_eq_freq, Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [show (j:ℝ) * (x / gridScale X δ - i / meshSize X) =
      gridFreq X δ j * x + i * (-(j:ℝ)/meshSize X) by unfold gridFreq; ring, phase_add]
  unfold triWeight
  push_cast
  ring

theorem fejerMass_total (hL : 0 < gridRadius X δ) (hL' : gridRadius X δ ≤ X) (x : ℝ) :
    (∑ i ∈ logMesh X, fejerMass X δ x i) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [fejerMass_eq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [sum_eq_single 0]
  · have hd : (meshSize X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (meshSize_pos X).ne'
    have hcard : ((logMesh X).card : ℂ) = (meshSize X : ℂ) := by
      exact_mod_cast congrArg Complex.ofReal (logMesh_card X)
    simp [triWeight_zero hL, gridFreq, hcard, hd]
  · intro j hj hj'
    rw [mesh_orthogonal hL' hj hj', mul_zero]
  · intro h
    exfalso
    exact h (prodGrid_mem.mpr ⟨by omega, by omega⟩)

theorem smoothTest_eq (hQ : 0 < gridScale X δ) (Y d e x : ℝ) :
    (smoothTest X δ Y d e x : ℂ) =
      ∑ j ∈ prodGrid X δ, (triWeight (gridRadius X δ) j : ℂ) *
        sharpFreq X δ Y d e j / (gridScale X δ : ℂ) * phase (gridFreq X δ j * x) := by
  have hQ' : (gridScale X δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  rw [smoothTest, Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [fejerMass_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  unfold sharpFreq meshStep
  generalize (∑ i ∈ meshSupport X δ Y d e, phase ((i:ℝ) * (-(j:ℝ)/meshSize X))) = z
  push_cast
  field_simp

end Erdos470.Elementary
end
end

/- ## ProdMoment -/
section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {ι : Type} {S : Finset ι} {X L : ℕ} {δ x t : ℝ} {i : ℤ}

private theorem dist_levelCount (f : ι → ℤ) (hf : Function.Injective f)
    (S : Finset ι) (u : ℝ) (i : ι) :
    (levelCount S (fun j => -|(f j:ℝ)-u|) i : ℝ) ≤ 2 * (1 + |(f i:ℝ)-u|) := by
  let d := |(f i:ℝ)-u|
  have hd : 0 ≤ d := abs_nonneg _
  let lo := ⌊u-d⌋
  let hi := ⌊u+d⌋
  have hlo : lo ≤ hi := Int.floor_mono (by linarith : u-d ≤ u+d)
  have hcard : levelCount S (fun j => -|(f j:ℝ)-u|) i ≤ (Icc lo hi).card := by
    apply card_le_card_of_injOn f _ (hf.injOn)
    intro j hj
    have hj' : |(f j:ℝ)-u| ≤ d := neg_le_neg_iff.mp (mem_filter.mp hj).2
    have hj₁ := abs_le.mp hj'
    rw [Finset.mem_coe, mem_Icc]
    constructor
    · have h : (lo:ℝ) ≤ (f j:ℝ) := by
        apply (Int.floor_le _).trans
        linarith
      exact_mod_cast h
    · exact Int.le_floor.mpr (by linarith)
  apply (Nat.cast_le.mpr hcard).trans
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  have h₁ : (hi:ℝ) ≤ u+d := Int.floor_le _
  have h₂ : u-d < (lo:ℝ)+1 := Int.lt_floor_add_one _
  change _ ≤ 2 * (1 + d)
  linarith

theorem sum_inv_dist_le (f : ι → ℤ) (hf : Function.Injective f)
    (S : Finset ι) (u : ℝ) :
    (∑ i ∈ S, (1 + |(f i:ℝ) - u|)⁻¹) ≤ 2 * (1 + log (S.card:ℝ)) := by
  let g i := -|(f i:ℝ)-u|
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_inv_levelCount S g) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have h : 0 < (levelCount S g i : ℝ) := by exact_mod_cast levelCount_pos S g hi
  rw [← div_eq_mul_inv, le_div_iff₀ h, inv_mul_le_iff₀ (by positivity), mul_comm _ (2:ℝ)]
  exact dist_levelCount f hf S u i

private theorem phase_extended_bound (ht : |t| ≤ 3/4) : |t| ≤ ‖phase t-1‖ := by
  have ht' := abs_le.mp ht
  by_cases h : |t| ≤ 1/2
  · exact le_trans (by linarith [abs_nonneg t]) (le_norm_phase_sub_one h)
  have h₁ : phase 1 = 1 := by simpa using prod_phase_int 1
  have h₂ : phase (-1) = 1 := by simpa using prod_phase_int (-1)
  rcases le_total t 0 with hs | hs
  · rw [abs_of_nonpos hs] at h ⊢
    have hh : |t+1| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₃ := le_norm_phase_sub_one hh
    rw [phase_add, h₁, mul_one, abs_of_nonneg (by linarith : 0 ≤ t+1)] at h₃
    linarith
  · rw [abs_of_nonneg hs] at h ⊢
    have hh : |t + -1| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₃ := le_norm_phase_sub_one hh
    rw [phase_add, h₂, mul_one, abs_of_nonpos (by linarith : t + -1 ≤ 0)] at h₃
    linarith

private theorem geometric_range_le (L : ℕ) (ht : |t| ≤ 3/4) :
    ‖∑ l ∈ range L, phase ((l:ℝ)*t)‖ * |t| ≤ 2 := by
  have hid : (∑ l ∈ range L, phase ((l:ℝ)*t)) * (phase t - 1) =
      phase ((L:ℝ)*t) - phase (((0:ℕ):ℝ) * t) := by
    rw [Finset.sum_mul]
    convert sum_range_sub (fun n : ℕ => phase ((n:ℝ) * t)) L using 1
    apply sum_congr rfl
    intro n _
    rw [mul_sub, mul_one, ← phase_add]
    congr 2
    push_cast
    ring
  apply (mul_le_mul_of_nonneg_left (phase_extended_bound ht) (norm_nonneg _)).trans
  rw [← norm_mul, hid]
  exact (norm_sub_le _ _).trans (by simp; norm_num)

private theorem moment_algebra {z t L D Q : ℝ}
    (hL : 0 < L) (hLD : L ≤ D) (hQ : 0 < Q)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (h₁ : z ≤ L) (h₂ : z * t ≤ 2) :
    z^2 / (L * D) * (Q*t) ≤ 6 * Q / L * (1+D*t)⁻¹ := by
  have hD : 0 < D := hL.trans_le hLD
  have h₃ : z^2 * t * (1+D*t) ≤ 6*D := by
    have ha := mul_le_mul h₂ h₁ hz (by norm_num : (0:ℝ) ≤ 2)
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hz ht) h₂ 2) hD.le
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  field_simp
  linarith

private theorem mesh_phase_abs (hQ : 0 < gridScale X δ) (hx : |x| ≤ gridScale X δ / 4)
    (hi : i ∈ logMesh X) : |x / gridScale X δ - (i:ℝ) / meshSize X| ≤ 3/4 := by
  have hx' : |x / gridScale X δ| ≤ 1/4 := by
    rw [abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    linarith
  have hi' : |(i:ℝ) / meshSize X| ≤ 1/2 := by
    rw [abs_div, abs_of_pos (meshSize_pos X), div_le_iff₀ (meshSize_pos X), meshSize]
    linarith [logMesh_abs hi]
  exact (abs_sub _ _).trans (by linarith)

private theorem fejerMass_moment_pt (hQ : 0 < gridScale X δ)
    (hL : 0 < gridRadius X δ) (hL' : gridRadius X δ ≤ X)
    (hx : |x| ≤ gridScale X δ / 4) (hi : i ∈ logMesh X) :
    fejerMass X δ x i * |x - meshStep X δ * i| ≤
      6 * gridScale X δ / gridRadius X δ *
      (1 + |(i:ℝ) - meshSize X * (x/gridScale X δ)|)⁻¹ := by
  let t := x / gridScale X δ - (i:ℝ) / meshSize X
  have hD := meshSize_pos X
  have h₁ : |x - meshStep X δ * i| = gridScale X δ * |t| := by
    rw [← abs_of_pos hQ, ← abs_mul]
    congr 1
    unfold t meshStep
    field_simp
  have h₂ : |(i:ℝ) - meshSize X * (x/gridScale X δ)| = meshSize X * |t| := by
    conv_rhs => lhs; rw [← abs_of_pos hD]
    rw [← abs_mul, abs_sub_comm]
    congr 1
    unfold t
    rw [mul_sub, mul_div_cancel₀ _ hD.ne']
  have h₃ : (gridRadius X δ:ℝ) ≤ meshSize X := by
    have h₄ : (gridRadius X δ:ℝ) ≤ X := by exact_mod_cast hL'
    unfold meshSize
    linarith [show 0 ≤ (X:ℝ) by positivity]
  rw [h₁,h₂]
  unfold fejerMass fejerShape
  apply moment_algebra (by positivity) h₃ hQ (norm_nonneg _) (abs_nonneg _) _
    (geometric_range_le _ (mesh_phase_abs hQ hx hi))
  exact (norm_sum_le _ _).trans (by simp)

def prodMoment (X : ℕ) (δ : ℝ) : ℝ :=
  12 * gridScale X δ / gridRadius X δ * (1 + log (meshSize X))

theorem prodMoment_nonneg (hQ : 0 < gridScale X δ) : 0 ≤ prodMoment X δ := by
  have h := Real.log_nonneg (meshSize_ge_one X)
  unfold prodMoment
  positivity

theorem fejerMass_first_moment (hQ : 0 < gridScale X δ)
    (hL : 0 < gridRadius X δ) (hL' : gridRadius X δ ≤ X)
    (hx : |x| ≤ gridScale X δ / 4) :
    (∑ i ∈ logMesh X, fejerMass X δ x i * |x - meshStep X δ * i|) ≤ prodMoment X δ := by
  apply (sum_le_sum (fun i hi => fejerMass_moment_pt hQ hL hL' hx hi)).trans
  rw [← Finset.mul_sum]
  have h := sum_inv_dist_le (fun i => i) Function.injective_id (logMesh X)
    (meshSize X * (x/gridScale X δ))
  rw [logMesh_card] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by unfold prodMoment; ring)

end Erdos470.Elementary
end
end

/- ## ProdTransforms -/
section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {X : ℕ} {δ Y d e C : ℝ} {i j : ℤ}

theorem endpoint_scale_bound {r : ℝ} (hY : 1 ≤ Y) (h₁ : -C ≤ r) (h₂ : r ≤ C) :
    |r / Y| ≤ C := by
  have hp : 0 < Y := by linarith
  rw [abs_div, abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) hY).trans (abs_le.mpr ⟨h₁,h₂⟩)

private theorem mesh_support_bound {x : ℝ} (hY : 1 ≤ Y) (hd : -C ≤ d)
    (he : e ≤ C) (hx : d / Y < x ∧ x ≤ e / Y) : |x| ≤ C := by
  have hp : 0 < Y := by linarith
  have hde : d ≤ e := (div_le_div_iff_of_pos_right hp).mp (hx.1.le.trans hx.2)
  have hd' := abs_le.mp (endpoint_scale_bound hY hd (hde.trans he))
  have he' := abs_le.mp (endpoint_scale_bound hY (hd.trans hde) he)
  exact abs_le.mpr ⟨hd'.1.trans hx.1.le, hx.2.trans he'.2⟩

private theorem mem_logMesh_of_support (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (he : e ≤ C)
    (hi : d / Y < meshStep X δ * i ∧ meshStep X δ * i ≤ e / Y) : i ∈ logMesh X := by
  have h := mesh_support_bound hY hd he hi
  rw [abs_mul, abs_of_pos (meshStep_pos hQ), meshStep, div_mul_eq_mul_div,
    div_le_iff₀ (meshSize_pos X)] at h
  have h₁ := mul_le_mul_of_nonneg_right hC (meshSize_pos X).le
  have h₂ : |(i:ℝ)| ≤ meshSize X / 4 := by
    apply (mul_le_mul_iff_of_pos_left hQ).mp
    linarith
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have h₃ : |(i:ℝ)| ≤ X := h₂.trans (by unfold meshSize; linarith)
  exact mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp h₃).1, by exact_mod_cast (abs_le.mp h₃).2⟩

theorem meshSupport_eq (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (he : e ≤ C) :
    meshSupport X δ Y d e =
      Ioc ⌊d / (meshStep X δ * Y)⌋ ⌊e / (meshStep X δ * Y)⌋ := by
  have hp := meshStep_pos hQ
  have hy : 0 < Y := by linarith
  ext i
  rw [meshSupport, mem_filter, mem_Ioc, Int.floor_lt, Int.le_floor,
    div_lt_iff₀ (mul_pos hp hy), le_div_iff₀ (mul_pos hp hy)]
  have h : d / Y < meshStep X δ * i ∧ meshStep X δ * i ≤ e / Y ↔
      d < (i:ℝ) * (meshStep X δ * Y) ∧ (i:ℝ) * (meshStep X δ * Y) ≤ e := by
    rw [div_lt_iff₀ hy, le_div_iff₀ hy, mul_comm (meshStep X δ) (i:ℝ), mul_assoc]
  exact ⟨fun hh => h.mp hh.2, fun hh =>
    ⟨mem_logMesh_of_support hX hQ hC hY hd he (h.mpr hh), h.mpr hh⟩⟩

private theorem interval_count_error {A d e : ℝ} (hA : 0 < A) (hde : d ≤ e) :
    |A * ((Ioc ⌊d/A⌋ ⌊e/A⌋).card:ℝ) - (e-d)| ≤ A := by
  have hf : ⌊d/A⌋ ≤ ⌊e/A⌋ := Int.floor_mono (div_le_div_of_nonneg_right hde hA.le)
  rw [Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
  have hd₁ := (le_div_iff₀ hA).mp (Int.floor_le (d/A))
  have hd₂ := (div_lt_iff₀ hA).mp (Int.lt_floor_add_one (d/A))
  have he₁ := (le_div_iff₀ hA).mp (Int.floor_le (e/A))
  have he₂ := (div_lt_iff₀ hA).mp (Int.lt_floor_add_one (e/A))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem meshSupport_count_error (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (hde : d ≤ e)
    (he : e ≤ C) :
    |meshStep X δ * Y * (meshSupport X δ Y d e).card - (e-d)| ≤ meshStep X δ * Y := by
  rw [meshSupport_eq hX hQ hC hY hd he]
  exact interval_count_error (mul_pos (meshStep_pos hQ) (by linarith)) hde

theorem meshSupport_count_le (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (hde : d ≤ e)
    (he : e ≤ C) (hstep : meshStep X δ * Y ≤ 1) :
    meshStep X δ * Y * (meshSupport X δ Y d e).card ≤ 2*C+1 := by
  have h := abs_le.mp (meshSupport_count_error hX hQ hC hY hd hde he)
  linarith

theorem sharpFreq_bound (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (hde : d ≤ e)
    (he : e ≤ C) (hstep : meshStep X δ * Y ≤ 1) (j : ℤ) :
    ‖sharpFreq X δ Y d e j‖ ≤ 2*C+1 := by
  have hp : 0 < meshStep X δ * Y := mul_pos (meshStep_pos hQ) (by linarith)
  rw [sharpFreq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  apply le_trans _ (meshSupport_count_le hX hQ hC hY hd hde he hstep)
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact (norm_sum_le _ _).trans (by simp)

theorem sharpFreq_decay (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (he : e ≤ C)
    (hL : gridRadius X δ ≤ X) (hj : j ∈ prodGrid X δ) (hj' : 0 < |gridFreq X δ j|) :
    ‖sharpFreq X δ Y d e j‖ ≤ Y / |gridFreq X δ j| := by
  have hp : 0 < meshStep X δ * Y := mul_pos (meshStep_pos hQ) (by linarith)
  have hD := meshSize_pos X
  have hj₀ : (j:ℝ) ≠ 0 := by
    intro h
    simp [gridFreq,h] at hj'
  have hj₁ : 0 < |-(j:ℝ) / meshSize X| := abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr hj₀) hD.ne')
  have hI (m n : ℤ) : Ioc m n = Icc (m+1) n := by
    ext i
    rw [mem_Ioc, mem_Icc]
    omega
  rw [sharpFreq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    meshSupport_eq hX hQ hC hY hd he, hI]
  apply (mul_le_mul_of_nonneg_left (prod_geometric_le _ _ hj₁ (grid_index_abs hL hj)) hp.le).trans_eq
  rw [gridFreq, meshStep, abs_div, abs_neg, abs_of_pos hD, abs_div, abs_of_pos hQ]
  field_simp

private theorem weighted_constant_error {ι : Type} (S : Finset ι) (F : ι → ℂ)
    {A B E : ℝ} (hA : 0 ≤ A) (hf : ∀ i ∈ S, ‖F i - 1‖ ≤ E) :
    ‖(A:ℂ) * (∑ i ∈ S, F i) - (B:ℂ)‖ ≤ A * S.card * E + |A * S.card - B| := by
  have hid : (A:ℂ) * (∑ i ∈ S, F i) - (B:ℂ) =
      (A:ℂ) * (∑ i ∈ S, (F i - 1)) + ((A * S.card - B:ℝ):ℂ) := by
    rw [sum_sub_distrib]
    simp
    ring
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA,
    Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hA
  exact (norm_sum_le_of_le S hf).trans_eq (by simp)

theorem sharpFreq_near (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (hde : d ≤ e)
    (he : e ≤ C) (hstep : meshStep X δ * Y ≤ 1) (j : ℤ) :
    ‖sharpFreq X δ Y d e j - ((e-d:ℝ):ℂ)‖ ≤
      (2*C+1) * (2*π * C * |gridFreq X δ j|) + meshStep X δ * Y := by
  have hc : 0 ≤ C := by linarith
  have hp : 0 < meshStep X δ * Y := mul_pos (meshStep_pos hQ) (by linarith)
  unfold sharpFreq
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_right (meshSupport_count_le hX hQ hC hY hd hde he hstep)
      (by positivity : 0 ≤ 2*π * C * |gridFreq X δ j|))
    (meshSupport_count_error hX hQ hC hY hd hde he))
  apply weighted_constant_error _ _ hp.le
  intro i hi
  have hx := mesh_support_bound hY hd he (mem_filter.mp hi).2
  have heq : (i:ℝ) * (-(j:ℝ) / meshSize X) = -(meshStep X δ * i * gridFreq X δ j) := by
    unfold meshStep gridFreq
    field_simp
  apply (norm_phase_sub_one_le _).trans
  rw [heq, abs_neg, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by positivity)) (abs_nonneg _)

end Erdos470.Elementary
end
end

/- ## ProdEndpoint -/
section

open Finset Real
noncomputable section
namespace Erdos470.Elementary

def endpointMass (X : ℕ) (δ x r : ℝ) : ℝ :=
  ∑ i ∈ (logMesh X).filter (fun i : ℤ => |x-r| ≤ |x-meshStep X δ * i|), fejerMass X δ x i

variable {X : ℕ} {δ x d e Y r C : ℝ}

theorem endpointMass_nonneg (X : ℕ) (δ x r : ℝ) : 0 ≤ endpointMass X δ x r :=
  sum_nonneg fun _ _ => fejerMass_nonneg _ _ _ _

theorem endpointMass_le_one (hL : 0 < gridRadius X δ) (hL' : gridRadius X δ ≤ X)
    (x r : ℝ) : endpointMass X δ x r ≤ 1 := by
  apply le_trans _ (fejerMass_total hL hL' x).le
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => fejerMass_nonneg _ _ _ _)

theorem endpointMass_moment (hQ : 0 < gridScale X δ) (hL : 0 < gridRadius X δ)
    (hL' : gridRadius X δ ≤ X) (hx : |x| ≤ gridScale X δ / 4) (r : ℝ) :
    endpointMass X δ x r * |x-r| ≤ prodMoment X δ := by
  apply le_trans _ (fejerMass_first_moment hQ hL hL' hx)
  rw [endpointMass, Finset.sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i : ℤ => |x-r| ≤ |x-meshStep X δ * i|) (logMesh X))
    (fun _ _ _ => mul_nonneg (fejerMass_nonneg _ _ _ _) (abs_nonneg _)))
  exact sum_le_sum fun _ hi =>
    mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 (fejerMass_nonneg _ _ _ _)

private theorem endpoint_pt {x y a b K : ℝ} (hK : 0 ≤ K) :
    |(if a < x ∧ x ≤ b then K else 0) - (if a < y ∧ y ≤ b then K else 0)| ≤
      (if |x-a| ≤ |x-y| then K else 0) + (if |x-b| ≤ |x-y| then K else 0) := by
  have h₁ : 0 ≤ (if |x-a| ≤ |x-y| then K else 0) := by split <;> linarith
  have h₂ : 0 ≤ (if |x-b| ≤ |x-y| then K else 0) := by split <;> linarith
  by_cases hx : a < x ∧ x ≤ b
  · rw [if_pos hx]
    by_cases hy : a < y ∧ y ≤ b
    · rw [if_pos hy, sub_self, abs_zero]
      exact add_nonneg h₁ h₂
    rw [if_neg hy, sub_zero, abs_of_nonneg hK]
    rcases le_or_gt y a with h|h
    · have heq : |x-a| ≤ |x-y| :=
        (abs_of_nonneg (sub_nonneg.mpr hx.1.le)).le.trans
          (le_trans (by linarith : x-a ≤ x-y) (le_abs_self _))
      rw [if_pos heq]
      exact le_add_of_nonneg_right h₂
    · have hy' : b < y := not_le.mp (fun he => hy ⟨h,he⟩)
      have heq : |x-b| ≤ |x-y| :=
        (abs_of_nonpos (sub_nonpos.mpr hx.2)).le.trans
          (le_trans (by linarith : -(x-b) ≤ -(x-y)) (neg_le_abs _))
      rw [if_pos heq]
      exact le_add_of_nonneg_left h₁
  · rw [if_neg hx]
    by_cases hy : a < y ∧ y ≤ b
    · rw [if_pos hy, zero_sub, abs_neg, abs_of_nonneg hK]
      rcases le_or_gt x a with h|h
      · have heq : |x-a| ≤ |x-y| :=
          (abs_of_nonpos (sub_nonpos.mpr h)).le.trans
            (le_trans (by linarith [hy.1] : -(x-a) ≤ -(x-y)) (neg_le_abs _))
        rw [if_pos heq]
        exact le_add_of_nonneg_right h₂
      · have hx' : b < x := not_le.mp (fun he => hx ⟨h,he⟩)
        have heq : |x-b| ≤ |x-y| :=
          (abs_of_nonneg (sub_nonneg.mpr hx'.le)).le.trans
            (le_trans (by linarith [hy.2] : x-b ≤ x-y) (le_abs_self _))
        rw [if_pos heq]
        exact le_add_of_nonneg_left h₁
    · rw [if_neg hy, sub_self, abs_zero]
      exact add_nonneg h₁ h₂

theorem smooth_error_pt (hL : 0 < gridRadius X δ) (hL' : gridRadius X δ ≤ X)
    (hY : 0 ≤ Y) (d e x : ℝ) :
    |sharpTest Y d e x - smoothTest X δ Y d e x| ≤
      Y * (endpointMass X δ x (d/Y) + endpointMass X δ x (e/Y)) := by
  let K := fejerMass X δ x
  let A (i : ℤ) := if d/Y < x ∧ x ≤ e/Y then K i else 0
  let B (i : ℤ) := if d/Y < meshStep X δ * i ∧ meshStep X δ * i ≤ e/Y then K i else 0
  have h₁ : sharpTest Y d e x = Y * ∑ i ∈ logMesh X, A i := by
    unfold sharpTest A K
    split
    · simp only [fejerMass_total hL hL', mul_one]
    · simp
  have h₂ : smoothTest X δ Y d e x = Y * ∑ i ∈ logMesh X, B i := by
    rw [smoothTest, meshSupport, sum_filter]
  rw [h₁,h₂, ← mul_sub, abs_mul, abs_of_nonneg hY, ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hY
  rw [endpointMass, endpointMass, sum_filter, sum_filter, ← sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => endpoint_pt (fejerMass_nonneg _ _ _ _))

private theorem gap_log_le {a n : ℝ} (ha : 0 < a) (hn : 0 < n) :
    |n-a| ≤ (n + |n-a|) * |log n - log a| := by
  rcases le_total a n with h|h
  · have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hn)
    rw [Real.log_div ha.ne' hn.ne'] at h₁
    have h₂ := (le_div_iff₀ hn).mp (show log a - log n + 1 ≤ a / n by linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
      (abs_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha h))]
    linarith
  · have h₁ := Real.log_le_sub_one_of_pos (div_pos hn ha)
    rw [Real.log_div hn.ne' ha.ne'] at h₁
    have h₂ := (le_div_iff₀ ha).mp (show log n - log a + 1 ≤ n / a by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hn h))]
    linarith

private theorem endpoint_algebra {n a P A E : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hP : 0 ≤ P) (hP' : P ≤ 1) (hE : 0 ≤ E)
    (hA : 0 ≤ A) (hA' : A ≤ 1) (haA : 1 ≤ a*A)
    (h : P * |log n - log a| ≤ E) :
    n⁻¹ * P ≤ (A + 2*E) * (1 + |n-a|)⁻¹ + 2*E * n⁻¹ := by
  have h₁ : P * |n-a| ≤ (n + |n-a|) * E := by
    apply (mul_le_mul_of_nonneg_left (gap_log_le ha hn) hP).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h₂ : P ≤ n*A + P * |n-a| := by
    have hgap : a ≤ n + |n-a| := by linarith [neg_le_abs (n-a)]
    calc
      P ≤ P * (a*A) := le_mul_of_one_le_right hP haA
      _ ≤ P * ((n + |n-a|)*A) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hgap hA) hP
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hP' (mul_nonneg hn.le hA),
        mul_le_mul_of_nonneg_left hA' (mul_nonneg hP (abs_nonneg (n-a)))]
  field_simp
  linarith

theorem endpointMass_bound (hQ : 0 < gridScale X δ) (hL : 0 < gridRadius X δ)
    (hL' : gridRadius X δ ≤ X) (hX : exp C ≤ X) (hr : |r| ≤ C)
    {n : ℕ} (hn : 0 < n) (hx : |log ((n:ℝ)/X)| ≤ gridScale X δ / 4) :
    (n:ℝ)⁻¹ * endpointMass X δ (log ((n:ℝ)/X)) r ≤
      (exp C / X + 2 * prodMoment X δ) * (1 + |(n:ℝ) - X * exp r|)⁻¹ +
      2 * prodMoment X δ * (n:ℝ)⁻¹ := by
  have hx₀ : 0 < (X:ℝ) := (exp_pos C).trans_le hX
  have hn₀ : 0 < (n:ℝ) := by positivity
  have h₁ : 1 ≤ (X:ℝ) * exp r * (exp C / X) := by
    rw [show (X:ℝ) * exp r * (exp C / X) = exp r * exp C by field_simp, ← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith [(abs_le.mp hr).1])
  apply endpoint_algebra hn₀ (by positivity) (endpointMass_nonneg _ _ _ _)
    (endpointMass_le_one hL hL' _ _) (prodMoment_nonneg hQ) (by positivity)
    ((div_le_one hx₀).mpr hX) h₁
  have hlog : log (n:ℝ) - log ((X:ℝ)*exp r) = log ((n:ℝ)/X) - r := by
    rw [Real.log_mul hx₀.ne' (exp_pos _).ne', Real.log_div hn₀.ne' hx₀.ne', Real.log_exp]
    ring
  rw [hlog]
  exact endpointMass_moment hQ hL hL' hx r

variable {a b : ℝ}

theorem prod_band_log_card (hX : 1 ≤ (X:ℝ)) (hb : 0 ≤ b) :
    log ((band X a b).card:ℝ) ≤ b * log (X:ℝ) := by
  have hX₀ : 0 < (X:ℝ) := by linarith
  rcases Nat.eq_zero_or_pos (band X a b).card with h|h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg hb (Real.log_nonneg hX)
  have h₁ : (band X a b).card ≤ ⌊(X:ℝ)^b⌋₊ := by
    rw [band, Nat.card_Ioc]
    exact Nat.sub_le _ _
  exact (Real.log_le_log (by positivity) ((Nat.cast_le.mpr h₁).trans
    (Nat.floor_le (by positivity)))).trans_eq (Real.log_rpow hX₀ _)

theorem sum_endpointMass (hQ : 0 < gridScale X δ) (hL : 0 < gridRadius X δ)
    (hL' : gridRadius X δ ≤ X) (hX : exp C ≤ X) (hc : 0 ≤ C) (hr : |r| ≤ C)
    (hb : 0 ≤ b) (hx : ∀ n ∈ band X a b, |log ((n:ℝ)/X)| ≤ gridScale X δ / 4) :
    (∑ n ∈ band X a b, (n:ℝ)⁻¹ * endpointMass X δ (log ((n:ℝ)/X)) r) ≤
      (2 * exp C / X + 6 * prodMoment X δ) * (1 + b * log (X:ℝ)) := by
  have hx₀ : 1 ≤ (X:ℝ) := (Real.one_le_exp_iff.mpr hc).trans hX
  have hM := prodMoment_nonneg hQ
  have h := sum_inv_dist_le (fun n : ℕ => (n:ℤ)) Nat.cast_injective (band X a b)
    ((X:ℝ) * exp r)
  simp only [Int.cast_natCast] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (prod_band_log_card hx₀ hb)) (by norm_num))
  apply (sum_le_sum (fun n hn =>
    endpointMass_bound hQ hL hL' hX hr (prod_band_pos hn) (hx n hn))).trans
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left h' (by positivity))
    (mul_le_mul_of_nonneg_left (prod_band_harmonic hx₀ hb) (by positivity))).trans_eq (by ring)

theorem smooth_error_sum (hQ : 0 < gridScale X δ) (hL : 0 < gridRadius X δ)
    (hL' : gridRadius X δ ≤ X) (hX : exp C ≤ X)
    (hY : 1 ≤ Y) (hd : -C ≤ d) (hde : d ≤ e) (he : e ≤ C)
    (hb : 0 ≤ b) (hx : ∀ n ∈ band X a b, |log ((n:ℝ)/X)| ≤ gridScale X δ / 4) :
    (∑ n ∈ band X a b, (n:ℝ)⁻¹ *
      |sharpTest Y d e (log ((n:ℝ)/X)) - smoothTest X δ Y d e (log ((n:ℝ)/X))|) ≤
      Y * ((4 * exp C / X + 12 * prodMoment X δ) * (1 + b * log (X:ℝ))) := by
  have hc : 0 ≤ C := by linarith
  have hy : 0 ≤ Y := by linarith
  have h₁ := sum_endpointMass hQ hL hL' hX hc (endpoint_scale_bound hY hd (hde.trans he)) hb hx
  have h₂ := sum_endpointMass hQ hL hL' hX hc (endpoint_scale_bound hY (hd.trans hde) he) hb hx
  apply (sum_le_sum (fun n (_ : n ∈ band X a b) =>
    mul_le_mul_of_nonneg_left (smooth_error_pt hL hL' hy d e (log ((n:ℝ)/X)))
      (show 0 ≤ (n:ℝ)⁻¹ by positivity))).trans
  simp_rw [mul_left_comm _ Y, mul_add]
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hy
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Erdos470.Elementary
end
end

/- ## ProdMeshGrowth -/
section

open Finset Real Filter
noncomputable section
namespace Erdos470.Elementary

variable {X : ℕ} {δ C M b ε : ℝ}

theorem ProdSlow.mesh_log : ProdSlow (fun X => log (meshSize X)) := by
  apply ((ProdSlow.const (log 3)).add ProdSlow.logarithm).mono
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx₀ : 0 < (X:ℝ) := by linarith
  have h₁ : meshSize X ≤ 3*(X:ℝ) := by unfold meshSize; linarith
  rw [abs_of_nonneg (Real.log_nonneg (meshSize_ge_one X))]
  apply (Real.log_le_log (meshSize_pos X) h₁).trans
  rw [Real.log_mul (by norm_num) hx₀.ne']
  exact le_abs_self _

theorem prod_radius_eventually (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, 0 < gridRadius X δ ∧ gridRadius X δ ≤ X ∧
      gridScale X δ / gridRadius X δ ≤ 6 * (X:ℝ)^(-(0.34:ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, (prod_scale_atTop hδ).eventually
    (eventually_ge_atTop 6), ProdSlow.grid_card_eventually_le hδ] with X hX hQ hG
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx₀ : 0 < (X:ℝ) := by linarith
  have ht : 1 ≤ (X:ℝ)^(0.34:ℝ) := Real.one_le_rpow hx (by norm_num)
  have h₁ : gridScale X δ * (X:ℝ)^(0.34:ℝ) / 3 < (gridRadius X δ:ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h₂ : 6 ≤ gridScale X δ * (X:ℝ)^(0.34:ℝ) := by nlinarith
  have hL : 0 < (gridRadius X δ:ℝ) := by linarith
  have hL' : (prodGrid X δ).card ≤ X := by exact_mod_cast hG
  rw [prodGrid_card] at hL'
  refine ⟨Nat.cast_pos.mp hL, by omega, ?_⟩
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ hL (by positivity)]
  linarith

theorem prod_mesh_eventually (hδ : 0 < δ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ X ∧ 0 < gridScale X δ ∧ 4*C ≤ gridScale X δ ∧
      0 < gridRadius X δ ∧ gridRadius X δ ≤ X ∧ meshStep X δ * (X:ℝ)^(0.335:ℝ) ≤ ε := by
  filter_upwards [eventually_ge_atTop 1, (prod_scale_atTop hδ).eventually
      (eventually_ge_atTop (max 1 (4*C))), prod_radius_eventually hδ,
      (ProdSlow.scale δ).neg_power_bound (show (0:ℝ) < 0.665 by norm_num) he]
      with X hX hQ hL h
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hQ' : 0 < gridScale X δ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hQ)
  have hd : (X:ℝ) ≤ meshSize X := by unfold meshSize; linarith
  refine ⟨hX, hQ', (le_max_right _ _).trans hQ, hL.1, hL.2.1, ?_⟩
  calc
    _ ≤ gridScale X δ / X * (X:ℝ)^(0.335:ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hQ'.le hx hd) (by positivity)
    _ = gridScale X δ * (X:ℝ)^(-(0.665:ℝ)) := by
      rw [show -(0.665:ℝ) = (0.335:ℝ)-1 by norm_num, Real.rpow_sub hx, Real.rpow_one]
      ring
    _ ≤ _ := h

theorem prodMoment_eventually (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, prodMoment X δ ≤
      72 * (1 + log (meshSize X)) * (X:ℝ)^(-(0.34:ℝ)) := by
  filter_upwards [prod_radius_eventually hδ] with X hL
  have hl := Real.log_nonneg (meshSize_ge_one X)
  unfold prodMoment
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL.2.2 (by norm_num : (0:ℝ) ≤ 12))
    (by positivity)).trans_eq (by ring)

theorem prod_mesh_error_eventually (hδ : 0 < δ) (hM : 0 ≤ M)
    (C : ℝ) (hb : 0 ≤ b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℝ, 1 ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      log (X:ℝ) * M * (Y * ((4 * exp C / X + 12 * prodMoment X δ) *
        (1 + b * log (X:ℝ)))) ≤ ε := by
  have hs : ProdSlow (fun X => log (X:ℝ) * M *
      (4 * exp C + 864 * (1 + log (meshSize X))) * (1 + b * log (X:ℝ))) := by
    open ProdSlow in
    exact ((logarithm.mul (const M)).mul ((const (4*exp C)).add
      ((const 864).mul ((const 1).add mesh_log)))).mul ((const 1).add ((const b).mul logarithm))
  filter_upwards [prodMoment_eventually hδ, eventually_ge_atTop 1,
    hs.neg_power_bound (show (0:ℝ) < 0.005 by norm_num) he] with X hm hX h
  intro Y hy hY
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hl := Real.log_nonneg hx
  have hD := Real.log_nonneg (meshSize_ge_one X)
  have hy₀ : 0 ≤ Y := by linarith
  have hinv : (X:ℝ)⁻¹ ≤ (X:ℝ)^(-(0.34:ℝ)) := by
    simpa only [Real.rpow_neg hx₀.le, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show -(1:ℝ) ≤ -(0.34:ℝ) by norm_num)
  have h₁ : 4 * exp C / X + 12 * prodMoment X δ ≤
      (4 * exp C + 864 * (1 + log (meshSize X))) * (X:ℝ)^(-(0.34:ℝ)) := by
    rw [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 4 * exp C)]
  apply le_trans _ h
  rw [show -(0.005:ℝ) = 0.335 + -(0.34:ℝ) by norm_num, Real.rpow_add hx₀]
  apply le_trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ 1 + b * log (X:ℝ) by positivity)) hy₀) (by positivity))
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hY (by positivity)) (by positivity)).trans_eq (by ring)

end Erdos470.Elementary
end
end

/- ## ProdSmooth -/
section

open Finset Real Filter PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {k X : ℕ} {δ C Y d e θ M ε : ℝ} {a b : Fin k → ℝ} {ξ : Fin k → ℕ → ℂ}

theorem boxSum_band_eq (hk : 0 < k) (hX : 0 < X) (θ : ℝ) (test : ℝ → ℝ) :
    boxSum X δ a b ξ θ test =
      ∑ n ∈ band X (∑ i, a i) (∑ i, b i),
        (log (X:ℝ) : ℂ) * (boxCoeff X δ a b ξ n / n) * phase (θ * log (n:ℝ)) *
          (test (log ((n:ℝ)/X)) : ℂ) := by
  let F (n : ℕ) := (log (X:ℝ) : ℂ) / n * phase (θ * log (n:ℝ)) *
    (test (log ((n:ℝ)/X)) : ℂ)
  trans ∑ v ∈ prodBox X a b, boxWeight X δ ξ v * F (∏ i, v i)
  · apply sum_congr rfl
    intro v _
    unfold F
    dsimp
    ring
  · rw [sum_prodBox hk hX]
    exact sum_congr rfl fun _ _ => by unfold F; ring

theorem boxSum_norm_diff (hk : 0 < k) (hX : 0 < X)
    (hcoeff : ∀ n ∈ band X (∑ i, a i) (∑ i, b i), ‖boxCoeff X δ a b ξ n‖ ≤ M)
    (θ : ℝ) (F G : ℝ → ℝ) :
    ‖boxSum X δ a b ξ θ F - boxSum X δ a b ξ θ G‖ ≤
      log (X:ℝ) * M * ∑ n ∈ band X (∑ i, a i) (∑ i, b i),
        (n:ℝ)⁻¹ * |F (log ((n:ℝ)/X)) - G (log ((n:ℝ)/X))| := by
  have hl : 0 ≤ log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  rw [boxSum_band_eq hk hX, boxSum_band_eq hk hX, ← sum_sub_distrib, Finset.mul_sum]
  apply norm_sum_le_of_le
  intro n hn
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul, norm_mul, norm_div,
    norm_phase, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_one, div_eq_mul_inv]
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hcoeff _ hn) hl) (by positivity)) (abs_nonneg _)

private theorem prodBox_upper (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ)
    (hb : ∀ i, b i ≤ 0.4) : (∑ i, b i) ≤ (10 / δ) / 4 := by
  have hsum : (∑ i, b i) ≤ (k:ℝ)*0.4 := by
    simpa using sum_le_sum (s:=univ) (fun i _ => hb i)
  apply hsum.trans
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ hδ]
  linarith

theorem prodBox_log_support (hk : 0 < k) (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ)
    (hb : ∀ i, b i ≤ 0.4) (hX : 0 < X) (a : Fin k → ℝ)
    (n : ℕ) (hn : n ∈ band X (∑ i, a i) (∑ i, b i)) :
    |log ((n:ℝ)/X)| ≤ gridScale X δ / 4 := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hn' : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos hn
  have hw : 0 ≤ log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hw' : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast prod_band_pos hn)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hδ' : 1 ≤ (10/δ)/4 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hδ]
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hδ' hw
  have h₂ := mul_le_mul_of_nonneg_right (prodBox_upper hK hδ hb) hw
  have h₃ := prod_band_log_le hX hn
  rw [Real.log_div hn'.ne' hx.ne', gridScale]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem boxSum_smooth_error (hk : 0 < k) (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ)
    (a : Fin k → ℝ) (hb₀ : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ 0.4)
    (hξ : ∀ i n, ‖ξ i n‖ ≤ 1) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y d e θ : ℝ, 1 ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      -C ≤ d → d ≤ e → e ≤ C →
      ‖boxSum X δ a b ξ θ (sharpTest Y d e) -
        boxSum X δ a b ξ θ (smoothTest X δ Y d e)‖ ≤ ε := by
  obtain ⟨M,hM,hcoeff⟩ := boxCoeff_bound hδ a b hξ
  have hM' : 0 ≤ M := by linarith
  have hb' : 0 ≤ ∑ i, b i := sum_nonneg fun _ _ => hb₀ _
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp C)),
    (prod_scale_atTop hδ).eventually (eventually_ge_atTop 1), prod_radius_eventually hδ,
    prod_mesh_error_eventually hδ hM' C hb' he] with X hX hx hQ hL h
  have hx' : 0 < X := by omega
  have hw : 0 ≤ log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx')
  intro Y d e θ hY hY' hd hde he'
  apply (boxSum_norm_diff hk hx' (hcoeff X hX) θ _ _).trans
  exact (mul_le_mul_of_nonneg_left
    (smooth_error_sum (by linarith : 0 < gridScale X δ) hL.1 hL.2.1 hx hY hd hde he' hb'
      (prodBox_log_support hk hK hδ hb hx' a))
    (mul_nonneg hw hM')).trans (h Y hY hY')

def boxSpectrum (X : ℕ) (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ)
    (θ : ℝ) (H : ℤ → ℂ) : ℂ :=
  ∑ j ∈ prodGrid X δ,
    ((δ/10:ℝ) : ℂ) * (triWeight (gridRadius X δ) j : ℂ) * H j *
      phase (-(gridFreq X δ j) * log (X:ℝ)) * ∏ i, gridPoly X δ (a i) (b i) (ξ i) θ j

private theorem boxSpectrum_at_freq (hk : 0 < k) (hX : 1 < X) (hδ : 0 < δ) (θ : ℝ)
    (H : ℤ → ℂ) (j : ℤ) :
    (∑ n ∈ band X (∑ i, a i) (∑ i, b i),
      (log (X:ℝ) : ℂ) * (boxCoeff X δ a b ξ n / n) * phase (θ * log (n:ℝ)) *
      ((triWeight (gridRadius X δ) j : ℂ) * H j / (gridScale X δ : ℂ) *
        phase (gridFreq X δ j * log ((n:ℝ)/X)))) =
      ((δ/10:ℝ) : ℂ) * (triWeight (gridRadius X δ) j : ℂ) * H j *
      phase (-(gridFreq X δ j) * log (X:ℝ)) * ∏ i, gridPoly X δ (a i) (b i) (ξ i) θ j := by
  have hx : 0 < X := by omega
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hX
  have hlog : 0 < log (X:ℝ) := Real.log_pos hx'
  have hscale : (log (X:ℝ):ℂ) / (gridScale X δ : ℂ) = ((δ/10:ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]
    congr 1
    unfold gridScale
    field_simp
  unfold gridPoly
  rw [prod_harmonic_eq hk hx, Finset.mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos hn
  have hv : gridFreq X δ j * log ((n:ℝ)/X) =
      -(gridFreq X δ j) * log (X:ℝ) + gridFreq X δ j * log (n:ℝ) := by
    rw [Real.log_div hn'.ne' (by positivity)]
    ring
  have hu : gridArg X δ θ j * log (n:ℝ) =
      θ * log (n:ℝ) + gridFreq X δ j * log (n:ℝ) := by
    rw [gridArg, add_mul]
    rfl
  rw [hv, phase_add, hu, phase_add, ← hscale]
  ring

theorem boxSum_spectral (hk : 0 < k) (hX : 1 < X) (hδ : 0 < δ)
    (Y d e θ : ℝ) :
    boxSum X δ a b ξ θ (smoothTest X δ Y d e) =
      boxSpectrum X δ a b ξ θ (sharpFreq X δ Y d e) := by
  have hw : 0 < log (X:ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hQ : 0 < gridScale X δ := by unfold gridScale; positivity
  rw [boxSum_band_eq hk (by omega : 0 < X)]
  simp_rw [smoothTest_eq hQ, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => boxSpectrum_at_freq hk hX hδ θ _ j

theorem boxSpectrum_sub (X : ℕ) (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ)
    (θ : ℝ) (H K : ℤ → ℂ) (c : ℂ) :
    boxSpectrum X δ a b ξ θ H - c * boxSpectrum X δ a b ξ θ K =
      boxSpectrum X δ a b ξ θ (fun j => H j - c * K j) := by
  unfold boxSpectrum
  rw [Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Erdos470.Elementary
end
end

/- ## ProdSpectrum -/
section

open Finset Real Filter PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {k X : ℕ} {δ t C M η ε θ ρ : ℝ} {a b : Fin k → ℝ} {ξ : Fin k → ℕ → ℂ}

private theorem spectrum_norm_le (hδ : 0 < δ) (hL : 0 < gridRadius X δ)
    (hη : 0 < η) (hM : 0 < M)
    (h₁ : (∑ j ∈ prodGrid X δ, ∏ i, ‖gridPoly X δ (a i) (b i) (ξ i) θ j‖) ≤ C)
    (h₂ : (∑ j ∈ prodGrid X δ with t ≤ |gridArg X δ θ j|,
       ∏ i, ‖gridPoly X δ (a i) (b i) (ξ i) θ j‖) ≤ ρ) (H : ℤ → ℂ)
    (hH : ∀ j ∈ prodGrid X δ, ‖H j‖ ≤ M)
    (hH' : ∀ j ∈ prodGrid X δ, |gridArg X δ θ j| < t → ‖H j‖ ≤ η) :
    ‖boxSpectrum X δ a b ξ θ H‖ ≤ (δ/10) * (η*C + M*ρ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ hη.le)
      (mul_le_mul_of_nonneg_left h₂ hM.le)) (by positivity))
  rw [sum_filter, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, Finset.mul_sum]
  apply norm_sum_le_of_le
  intro j hj
  simp only [norm_mul, norm_phase, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (triWeight_nonneg _ _), abs_of_pos (show 0 < δ / 10 by positivity),
    mul_one, norm_prod]
  have hw : δ / 10 * triWeight (gridRadius X δ) j ≤ δ / 10 :=
    mul_le_of_le_one_right (by positivity) (triWeight_le_one hL j)
  by_cases h : t ≤ |gridArg X δ θ j|
  · rw [if_pos h]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hw (hH j hj) (norm_nonneg _) (by positivity)) (by positivity)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · rw [if_neg h, mul_zero, add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hw (hH' j hj (not_le.mp h)) (norm_nonneg _) (by positivity)) (by positivity)

theorem boxSpectrum_criterion (hδ : 0 < δ) (hmean : HasProdMean δ a b ξ)
    (hM : 0 < M) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → ∀ᶠ X : ℕ in atTop,
      ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2/2 → ∀ H : ℤ → ℂ,
      (∀ j ∈ prodGrid X δ, ‖H j‖ ≤ M) →
      (∀ j ∈ prodGrid X δ, |gridArg X δ θ j| < t → ‖H j‖ ≤ η) →
        ‖boxSpectrum X δ a b ξ θ H‖ ≤ ε := by
  obtain ⟨⟨C,hC,h₁⟩,h₂⟩ := hmean
  let η := ε / 2 / ((δ/10) * C)
  let ρ := ε / 2 / ((δ/10) * M)
  have hη : 0 < η := by unfold η; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨η,hη,?_⟩
  intro t ht
  filter_upwards [h₁, h₂ t ρ ht hρ, prod_radius_eventually hδ] with X h₁' h₂' hL
  intro θ hθ H hH hH'
  apply (spectrum_norm_le hδ hL.1 hη hM (h₁' θ hθ) (h₂' θ hθ) H hH hH').trans_eq
  unfold η ρ
  field_simp
  ring

private theorem gridFreq_decay_input {Y : ℝ} (hη : 0 < η) (hY : 1 ≤ Y)
    (hθ : (1+1/η) * Y ≤ |θ|) {j : ℤ} (hj : |gridArg X δ θ j| < 1) :
    0 < |gridFreq X δ j| ∧ Y / |gridFreq X δ j| ≤ η := by
  have h₁ : |θ| ≤ |gridArg X δ θ j| + |gridFreq X δ j| := by
    simpa only [gridArg, gridFreq, add_sub_cancel_right] using
      abs_sub (gridArg X δ θ j) (gridFreq X δ j)
  have h₂ : Y / η ≤ |gridFreq X δ j| := by
    rw [add_mul, one_mul, one_div, inv_mul_eq_div] at hθ
    linarith
  have hv : 0 < |gridFreq X δ j| := (div_pos (by linarith) hη).trans_le h₂
  exact ⟨hv, (div_le_iff₀ hv).mpr ((div_le_iff₀ hη).mp h₂ |>.trans_eq (mul_comm _ _))⟩

theorem boxSpectrum_shift (hδ : 0 < δ) (hmean : HasProdMean δ a b ξ)
    (hC : 0 < C) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ Y d e θ : ℝ,
      1 ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) → -C ≤ d → d ≤ e → e ≤ C →
      A * Y ≤ |θ| → |θ| ≤ (X:ℝ)^2/2 →
      ‖boxSpectrum X δ a b ξ θ (sharpFreq X δ Y d e)‖ ≤ ε := by
  obtain ⟨η,hη,h⟩ := boxSpectrum_criterion hδ hmean (by positivity : 0 < 2*C+1) he
  refine ⟨1 + 1/η, by positivity, ?_⟩
  filter_upwards [h 1 one_pos, prod_mesh_eventually hδ C (by norm_num : (0:ℝ) < 1)]
    with X h' hmesh
  obtain ⟨hX,hQ,hCQ,_,hL,hstep⟩ := hmesh
  intro Y d e θ hY hY' hd hde he' hθ hθ'
  have hstep' := (mul_le_mul_of_nonneg_left hY' (meshStep_pos hQ).le).trans hstep
  apply h' θ hθ' _ (fun j _ => sharpFreq_bound hX hQ hCQ hY hd hde he' hstep' j)
  intro j hj hj'
  obtain ⟨hpos,hle⟩ := gridFreq_decay_input hη hY hθ hj'
  exact (sharpFreq_decay hX hQ hCQ hY hd he' hL hj hpos).trans hle

theorem prod_compare_ratio {B d e : ℝ} (hB : 0 < B)
    (hd : -C ≤ d) (hde : d ≤ e) (he : e ≤ C) :
    ‖(((e-d)/B:ℝ):ℂ)‖ ≤ 2*C/B := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr hde) hB.le)]
  exact div_le_div_of_nonneg_right (by linarith) hB.le

private theorem norm_sub_scaled {H K c : ℂ} {M R : ℝ}
    (hH : ‖H‖ ≤ M) (hK : ‖K‖ ≤ M) (hc : ‖c‖ ≤ R) :
    ‖H - c*K‖ ≤ (1+R)*M := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul, add_mul, one_mul]
  exact add_le_add hH (mul_le_mul hc hK (norm_nonneg _) ((norm_nonneg _).trans hc))

private theorem sharpFreq_close {D Y d e α : ℝ} (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hD : 4*D ≤ gridScale X δ) (hD' : 0 < D)
    (hY : 1 ≤ Y) (hd : -D ≤ d) (hde : d ≤ e) (he : e ≤ D)
    (hstep : meshStep X δ * Y ≤ min 1 α) (j : ℤ)
    (hj : |gridArg X δ 0 j| < α / ((2*D+1) * (2*π*D))) :
    ‖sharpFreq X δ Y d e j - ((e-d:ℝ):ℂ)‖ ≤ 2*α := by
  have hv : |gridFreq X δ j| < α / ((2*D+1) * (2*π*D)) := by
    simpa only [gridFreq, gridArg, zero_add] using hj
  have h₁ := (lt_div_iff₀ (by positivity)).mp hv
  apply (sharpFreq_near hX hQ hD hY hd hde he (le_min_iff.mp hstep).1 j).trans
  linarith [(le_min_iff.mp hstep).2]

theorem boxSpectrum_compare {B : ℝ} (hδ : 0 < δ) (hmean : HasProdMean δ a b ξ)
    (hC : 0 < C) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y d e : ℝ,
      1 ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) → -C ≤ d → d ≤ e → e ≤ C →
      ‖boxSpectrum X δ a b ξ 0 (sharpFreq X δ Y d e) -
        (((e-d)/B:ℝ):ℂ) * boxSpectrum X δ a b ξ 0 (sharpFreq X δ 1 0 B)‖ ≤ ε := by
  let D := C+B
  let R := 2*C/B
  have hD : 0 < D := by unfold D; positivity
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨η,hη,h⟩ := boxSpectrum_criterion hδ hmean
    (by positivity : 0 < (1+R)*(2*D+1)) he
  let α := η/2 / (1+R)
  have hα : 0 < α := by unfold α; positivity
  let t := α / ((2*D+1)*(2*π*D))
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [h t ht, prod_mesh_eventually hδ D (lt_min one_pos hα)]
    with X h' hmesh
  obtain ⟨hX,hQ,hDQ,_,_,hstep⟩ := hmesh
  intro Y d e hY hY' hd hde he'
  have hd' : -D ≤ d := by unfold D; linarith
  have he'' : e ≤ D := by unfold D; linarith
  have h₀ : -D ≤ 0 := by linarith
  have h₁ : B ≤ D := by unfold D; linarith
  have hstep' := (mul_le_mul_of_nonneg_left hY' (meshStep_pos hQ).le).trans hstep
  have hstep₀ := (mul_le_mul_of_nonneg_left hY (meshStep_pos hQ).le).trans hstep'
  have hratio := prod_compare_ratio hB hd hde he'
  rw [boxSpectrum_sub]
  apply h' 0 (by rw [abs_zero]; positivity)
  · intro j _
    exact norm_sub_scaled
      (sharpFreq_bound hX hQ hDQ hY hd' hde he'' (le_min_iff.mp hstep').1 j)
      (sharpFreq_bound hX hQ hDQ le_rfl h₀ hB.le h₁ (le_min_iff.mp hstep₀).1 j)
      hratio
  · intro j _ hj
    have h₂ := sharpFreq_close hX hQ hDQ hD hY hd' hde he'' hstep' j hj
    have h₃ := sharpFreq_close hX hQ hDQ hD le_rfl h₀ hB.le h₁ hstep₀ j hj
    rw [sub_zero] at h₃
    have hc : (((e-d)/B:ℝ):ℂ) * (B:ℂ) = ((e-d:ℝ):ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hB.ne']
    have herr := norm_sub_scaled h₂ h₃ hratio
    rw [mul_sub _ _ (B:ℂ), hc, sub_sub_sub_cancel_right] at herr
    exact herr.trans_eq (by change (1+R)*(2*α) = η; unfold α; field_simp)

end Erdos470.Elementary
end
end

/- ## ProdSharp -/
section

open Finset Real Filter
noncomputable section
namespace Erdos470.Elementary

variable {k : ℕ} {δ : ℝ} {a b : Fin k → ℝ} {ξ : Fin k → ℕ → ℂ}

private theorem prod_transfer_error {S S' T T' c : ℂ} {R u E : ℝ}
    (hc : ‖c‖ ≤ R)
    (h₁ : ‖S - S'‖ ≤ u) (h₂ : ‖T - T'‖ ≤ u)
    (h₃ : ‖S' - c*T'‖ ≤ E) :
    ‖S - c*T‖ ≤ (1+R)*u + E := by
  have h : S - c*T = (S - S' - c*(T-T')) + (S' - c*T') := by ring
  rw [h]
  apply (norm_add_le _ _).trans
  apply add_le_add _ h₃
  apply (norm_sub_le _ _).trans
  rw [norm_mul, add_mul, one_mul]
  exact add_le_add h₁ (mul_le_mul hc h₂ (norm_nonneg _) ((norm_nonneg _).trans hc))

theorem hasSharpBox_of_mean (hk : 0 < k) (hK : (k:ℝ)*δ ≤ 2)
    (hδ : 0 < δ) (hb₀ : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ 0.4)
    (hξ : ∀ i n, ‖ξ i n‖ ≤ 1) (hmean : HasProdMean δ a b ξ) :
    HasSharpBox δ a b ξ := by
  constructor
  · intro C ε hC he
    obtain ⟨A,hA,hshift⟩ := boxSpectrum_shift hδ hmean hC (half_pos he)
    refine ⟨A,hA,?_⟩
    filter_upwards [eventually_ge_atTop 2, hshift,
      boxSum_smooth_error hk hK hδ a hb₀ hb hξ C (half_pos he)] with X hX hs hsm
    intro Y d e θ hY hY' hd hde he' hθ hθ'
    have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hy : 1 ≤ Y := (Real.one_le_rpow hx (by norm_num)).trans hY
    have h₁ := hsm Y d e θ hy hY' hd hde he'
    rw [boxSum_spectral hk hX hδ] at h₁
    have h₂ := hs Y d e θ hy hY' hd hde he' hθ hθ'
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves ε))
  · intro C B ε hC hB he
    let u := ε/2 / (1 + 2*C/B)
    have hu : 0 < u := by unfold u; positivity
    filter_upwards [eventually_ge_atTop 2, boxSpectrum_compare hδ hmean hC hB (half_pos he),
      boxSum_smooth_error hk hK hδ a hb₀ hb hξ C hu,
      boxSum_smooth_error hk hK hδ a hb₀ hb hξ B hu] with X hX hcmp hsm hbr
    intro Y d e hY hY' hd hde he'
    have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hy : 1 ≤ Y := (Real.one_le_rpow hx (by norm_num)).trans hY
    have h₁ := hsm Y d e 0 hy hY' hd hde he'
    have h₂ := hbr 1 0 B 0 le_rfl (Real.one_le_rpow hx (by norm_num))
      (neg_nonpos.mpr hB.le) hB.le le_rfl
    rw [boxSum_spectral hk hX hδ] at h₁ h₂
    have h₃ := hcmp Y d e hy hY' hd hde he'
    apply (prod_transfer_error (prod_compare_ratio hB hd hde he') h₁ h₂ h₃).trans_eq
    unfold u
    rw [mul_div_cancel₀ _ (by positivity), add_halves]

theorem hasSharpBox (hk : 3 ≤ k) (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ)
    (ha : ∀ i, δ ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ 0.4)
    (hA : 0.998 ≤ ∑ i, a i) (hξ : ∀ i n, ‖ξ i n‖ ≤ 1)
    (hKer : ∀ B c : ℝ, 0.2 ≤ B → B ≤ 0.4 → B ≤ c → HasProdKernel B c)
    (hLarge : ∀ i, HasProdLarge δ (a i) (b i) (ξ i)) : HasSharpBox δ a b ξ :=
  hasSharpBox_of_mean (by omega) hK hδ (fun i => hδ.le.trans ((ha i).trans (hab i).le))
    hb hξ (hasProdMean hk hδ ha hab hb hA hξ hKer hLarge)

end Erdos470.Elementary
end
end

/- ## ProdPartition -/
section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog

abbrev BoxIndex (k : ℕ) := Fin k → Fin (1000 * k)

private def cut (δ : ℝ) (k j : ℕ) := δ + (j:ℝ) * ((0.4-δ)/(1000*k))

def lowerBox (δ : ℝ) {k : ℕ} (r : BoxIndex k) (i : Fin k) := cut δ k (r i).val
def upperBox (δ : ℝ) {k : ℕ} (r : BoxIndex k) (i : Fin k) := cut δ k ((r i).val+1)

variable {X k n : ℕ} {δ : ℝ}

private theorem cut_last (hk : 0 < k) (δ : ℝ) : cut δ k (1000*k) = 0.4 := by
  unfold cut
  push_cast
  rw [mul_div_cancel₀ _ (by positivity)]
  ring

private theorem cut_strict (hk : 0 < k) (hδ : δ ≤ 0.001) : StrictMono (cut δ k) := by
  have h : 0 < 0.4-δ := by linarith
  intro i j hij
  unfold cut
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (by exact_mod_cast hij) (by positivity)) _

theorem lowerBox_le (hk : 0 < k) (hδ : δ ≤ 0.001) (r : BoxIndex k) (i : Fin k) :
    δ ≤ lowerBox δ r i := by
  have h := (cut_strict hk hδ).monotone (Nat.zero_le (r i).val)
  simpa [lowerBox,cut] using h

theorem lowerBox_lt_upper (hk : 0 < k) (hδ : δ ≤ 0.001) (r : BoxIndex k) (i : Fin k) :
    lowerBox δ r i < upperBox δ r i :=
  cut_strict hk hδ (Nat.lt_succ_self _)

theorem upperBox_le (hk : 0 < k) (hδ : δ ≤ 0.001) (r : BoxIndex k) (i : Fin k) :
    upperBox δ r i ≤ 0.4 :=
  ((cut_strict hk hδ).monotone (Nat.succ_le_iff.mpr (r i).isLt)).trans_eq (cut_last hk δ)

theorem upperBox_sum (hk : 0 < k) (hδ : 0 < δ) (r : BoxIndex k)
    (h : (∑ i, lowerBox δ r i) < 0.998) : (∑ i, upperBox δ r i) ≤ 0.999 := by
  have heq (i : Fin k) :
      upperBox δ r i = lowerBox δ r i + ((0.4-δ)/(1000*k)) := by
    unfold upperBox lowerBox cut
    push_cast
    ring
  simp_rw [heq]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₁ : (k:ℝ) * ((0.4-δ)/(1000*k)) = (0.4-δ)/1000 := by field_simp
  linarith

theorem largeBox_three (hk : 0 < k) (hδ : δ ≤ 0.001) (r : BoxIndex k)
    (h : 0.998 ≤ ∑ i, lowerBox δ r i) : 3 ≤ k := by
  have h₁ : (∑ i, lowerBox δ r i) ≤ (k:ℝ)*0.4 := by
    simpa using sum_le_sum (s:=univ) fun i _ =>
      (lowerBox_lt_upper hk hδ r i).le.trans (upperBox_le hk hδ r i)
  by_contra hn
  have h₂ : (k:ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
  linarith

private theorem cut_band_exists (hk : 0 < k) (hn : n ∈ band X δ 0.4) :
    ∃ j : Fin (1000*k), n ∈ band X (cut δ k j.val) (cut δ k (j.val+1)) := by
  let U (j : ℕ) := ⌊(X:ℝ)^(cut δ k j)⌋₊
  have h₁ : U 0 < n := by simpa [U,cut] using (mem_Ioc.mp hn).1
  have h₂ : n ≤ U (1000*k) := by simpa [U,cut_last hk] using (mem_Ioc.mp hn).2
  have h : ∃ j, n ≤ U j := ⟨_, h₂⟩
  let j := Nat.find h
  have hj : n ≤ U j := Nat.find_spec h
  have hj' : j ≤ 1000*k := Nat.find_min' h h₂
  have hj₀ : 0 < j := by
    by_contra hn'
    rw [Nat.eq_zero_of_le_zero (not_lt.mp hn')] at hj
    exact h₁.not_ge hj
  have hmin : U (j-1) < n := not_le.mp (Nat.find_min h (show j-1 < j by omega))
  refine ⟨⟨j-1,by omega⟩, mem_Ioc.mpr ⟨hmin, ?_⟩⟩
  change n ≤ U (j-1+1)
  rwa [Nat.sub_add_cancel hj₀]

private theorem lower_cut_mono (hk : 0 < k) (hδ : δ ≤ 0.001) (hX : 1 ≤ (X:ℝ)) :
    Monotone (fun j => ⌊(X:ℝ) ^ (cut δ k j)⌋₊) :=
  fun _ _ hij => Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hX ((cut_strict hk hδ).monotone hij))

private theorem cut_band_unique (hk : 0 < k) (hδ : δ ≤ 0.001) (hX : 1 ≤ (X:ℝ))
    {i j : ℕ} (hi : n ∈ band X (cut δ k i) (cut δ k (i+1)))
    (hj : n ∈ band X (cut δ k j) (cut δ k (j+1))) : i = j := by
  have hm := lower_cut_mono hk hδ hX
  obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hj₁.not_ge (hi₂.trans (hm h)))
  · exact h
  · exact False.elim (hi₁.not_ge (hj₂.trans (hm h)))

theorem prodBox_partition (hk : 0 < k) (hδ : δ ≤ 0.001) (hX : 1 ≤ (X:ℝ))
    (F : (Fin k → ℕ) → ℂ) :
    (∑ v ∈ prodBox X (fun _ => δ) (fun _ => 0.4), F v) =
      ∑ r : BoxIndex k, ∑ v ∈ prodBox X (lowerBox δ r) (upperBox δ r), F v := by
  symm
  rw [sum_sigma' _ _ (fun _ v => F v)]
  refine sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hv := (mem_sigma.mp hp).2
    apply mem_prodBox.mpr
    intro i
    have hn := mem_prodBox.mp hv i
    have h₁ := Real.rpow_le_rpow_of_exponent_le hX (lowerBox_le hk hδ p.1 i)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hX (upperBox_le hk hδ p.1 i)
    exact prod_mem_band_iff.mpr ⟨h₁.trans_lt (prod_mem_band_iff.mp hn).1,
      (prod_mem_band_iff.mp hn).2.trans h₂⟩
  · rintro ⟨r,v⟩ hp ⟨s,w⟩ hq heq
    change v = w at heq
    subst w
    have h₁ := mem_prodBox.mp (mem_sigma.mp hp).2
    have h₂ := mem_prodBox.mp (mem_sigma.mp hq).2
    have hrs : r = s := funext fun i =>
      Fin.ext (cut_band_unique hk hδ hX (h₁ i) (h₂ i))
    subst s
    rfl
  · intro v hv
    choose r hr using fun i => cut_band_exists hk (mem_prodBox.mp hv i)
    exact ⟨⟨r,v⟩,mem_sigma.mpr ⟨mem_univ _,mem_prodBox.mpr hr⟩,rfl⟩

def smallTuple (X : ℕ) (δ : ℝ) (k : ℕ) (F : ℕ → ℂ) : ℂ :=
  (log (X:ℝ):ℂ) * multilinear ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.4:ℝ)⌋₊ k F

theorem norm_smallTuple (hX : 1 ≤ X) (δ : ℝ) (k : ℕ) (F : ℕ → ℂ) :
    ‖smallTuple X δ (k+1) F‖ = smallFactors X δ k F := by
  rw [smallTuple, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (Real.log_nonneg (by exact_mod_cast hX))]
  rfl

theorem smallTuple_sub_mul (X : ℕ) (δ : ℝ) (k : ℕ) (F G : ℕ → ℂ) (c : ℂ) :
    smallTuple X δ k (fun n => F n - c * G n) =
      smallTuple X δ k F - c * smallTuple X δ k G := by
  simp only [smallTuple, multilinear, sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem smallTuple_mul (X : ℕ) (δ : ℝ) (k : ℕ) (F : ℕ → ℂ) (c : ℂ) :
    smallTuple X δ k (fun n => c * F n) = c * smallTuple X δ k F := by
  simp only [smallTuple, multilinear, ← Finset.mul_sum]
  ring

theorem smallTuple_full (hX : 1 ≤ (X:ℝ)) (hδ : 0 < δ) (k : ℕ) (F : ℕ → ℂ) :
    smallTuple X δ k F =
      (log (X:ℝ):ℂ) * ∑ v ∈ prodBox X (fun _ : Fin k => δ) (fun _ => 0.4),
        boxWeight X δ (fun _ _ => 1) v * F (∏ i, v i) := by
  let z := ⌊(X:ℝ)^δ⌋₊
  let M := ⌊(X:ℝ)^(0.4:ℝ)⌋₊
  let T := tapes z M (Fin k)
  let S := prodBox X (fun _ : Fin k => δ) (fun _ => 0.4)
  have hz : 1 ≤ z := Nat.le_floor (by simpa using Real.one_le_rpow hX hδ.le)
  have hTS : T ⊆ S := by
    intro v hv
    apply mem_prodBox.mpr
    intro i
    have hi := mem_tapes.mp hv i
    exact mem_Ioc.mpr ⟨choice_large hi,(mem_choices.mp hi).2.1⟩
  unfold smallTuple multilinear
  congr 1
  symm
  rw [← sum_subset hTS]
  · apply sum_congr rfl
    intro v hv
    have hr (i) : Rough ⌊(X:ℝ)^δ⌋₊ (v i) := (mem_choices.mp (mem_tapes.mp hv i)).2.2
    unfold boxWeight
    simp [rho, hr]
  · intro v hv hv'
    have h : boxWeight X δ (fun _ _ => 1) v = 0 := by
      by_contra hn
      apply hv'
      have hr := boxWeight_rough hn
      apply mem_tapes.mpr
      intro i
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_prodBox.mp hv i)
      exact mem_choices.mpr ⟨hz.trans_lt h₁,h₂,hr.of_dvd (dvd_prod_of_mem v (mem_univ i))⟩
    rw [h,zero_mul]

end Erdos470.Elementary.Transfer
end
end

/- ## HSlope -/
section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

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

theorem db_neg_log (v a b : ℝ) (hv : 0 ≤ v) (ha : 0 < a) :
    DB 2 (fun x => -v * log x) a b (v / b^2) (v / a^2) := by
  simpa [Nat.factorial_one] using db_log 0 v 0 a b hv ha

theorem db_neg_log_first (v a b : ℝ) (hv : 0 ≤ v) (ha : 0 < a) :
    DB 1 (fun x => -v * log x) a b (-(v / a)) (-(v / b)) := by
  rw [DB]
  refine ⟨fun x => -v * x⁻¹, fun x hx => (hasDerivAt_log (ha.trans_le hx.1).ne').const_mul _, ?_⟩
  rw [DB]
  intro x hx
  rw [neg_mul, ← div_eq_mul_inv]
  exact ⟨neg_le_neg (div_le_div_of_nonneg_left hv ha hx.1),
    neg_le_neg (div_le_div_of_nonneg_left hv (ha.trans_le hx.1) hx.2)⟩

end Erdos470.Elementary
end
end

/- ## HHigher -/
section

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

theorem dyadic_card {N T : ℝ} (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N) :
    ((block N T).card : ℝ) ≤ 3*N := by
  rw [block, Nat.card_Ico, Nat.cast_sub (cut_mono hT)]
  linarith [cut_le (show 0 ≤ T by linarith),lt_cut N]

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

theorem reciprocal_amp {s : Finset ℕ} {N : ℝ} (hN : 0 < N)
    (hs : ∀ i ∈ s, N ≤ (i:ℝ)) :
    Amp s (fun i => (i:ℂ)⁻¹) N⁻¹ (N^2)⁻¹ := by
  constructor
  · intro i hi
    rw [norm_inv, Complex.norm_natCast]
    exact (inv_le_inv₀ (hN.trans_le (hs i hi)) hN).mpr (hs i hi)
  · intro i hi hi'
    have h₀ := hs i hi
    have h₁ := hs (i+1) hi'
    have hpos : 0 < i := Nat.cast_pos.mp (hN.trans_le h₀)
    rw [inv_sub_inv (a := ((i+1:ℕ):ℂ)) (b := (i:ℂ))
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (Nat.cast_ne_zero.mpr hpos.ne'), norm_div, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one,
      show (i:ℂ) - (i+1) = -1 by ring, norm_neg, norm_one, one_div]
    refine (inv_le_inv₀ (by positivity) (by positivity)).mpr ?_
    rw [sq]
    exact mul_le_mul h₁ h₀ hN.le (by positivity)

theorem reciprocal_block_amp {N T : ℝ} (hN : 0 < N) (hT : N ≤ T) :
    Amp (block N T) (fun i => (i:ℂ)⁻¹) N⁻¹ (N^2)⁻¹ :=
  reciprocal_amp hN (fun _ hi => ((mem_block hN.le (hN.le.trans hT)).mp hi).1.le)

theorem dyadic_trivial {N T : ℝ} (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (φ : ℕ → ℝ) :
    ‖∑ n ∈ block N T, (n:ℂ)⁻¹ * phase (φ n)‖ ≤ 3 := by
  have hp : 0 < N := by linarith
  exact (amp_trivial (reciprocal_block_amp hp hT) φ).trans
    ((mul_le_mul_of_nonneg_right (dyadic_card hN hT hT') (inv_nonneg.mpr hp.le)).trans_eq
      (by field_simp))

end Erdos470.Elementary
end
end

/- ## HLog -/
section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

theorem pow_eventually (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, C ≤ (X:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

theorem pow_dominates {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^a ≤ (X:ℝ)^b := by
  filter_upwards [pow_eventually C (sub_pos.mpr hab),eventually_ge_atTop 1] with X h hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  rwa [← le_div_iff₀ (by positivity), ← Real.rpow_sub hx]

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

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N]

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

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

structure Twist (q : ℕ) (ξ : ℕ → ℂ) : Prop where
  bound : ∀ i, ‖ξ i‖ ≤ 1
  congr : ∀ i j, i % q = j % q → ξ i = ξ j

namespace Twist
variable {q : ℕ} {ξ ζ : ℕ → ℂ}

theorem const {z : ℂ} (hz : ‖z‖ ≤ 1) (q : ℕ) : Twist q (fun _ => z) :=
  ⟨fun _ => hz,fun _ _ _ => rfl⟩

theorem one (q : ℕ) : Twist q (fun _ => 1) := const (by simp) q

theorem scale (h : Twist q ξ) (m : ℕ) : Twist q (fun i => ξ (m*i)) := by
  refine ⟨fun i => h.bound _,fun i j hij => h.congr _ _ ?_⟩
  rw [Nat.mul_mod, Nat.mul_mod m j, hij]

theorem of_mod (h : Twist q ξ) (i : ℕ) : ξ (i % q) = ξ i :=
  h.congr _ _ (Nat.mod_mod _ _)

theorem modq (h : Twist q ξ) (i : ℕ) : ξ (i + q) = ξ i :=
  h.congr _ _ (Nat.add_mod_right _ _)

theorem residue_indicator (q r : ℕ) :
    Twist q (fun n => if n % q = r then 1 else 0) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · split <;> simp
  · rw [hij]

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

/- ## ProdResidue -/
section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer

def idealTest (X : ℕ) (Y d e θ : ℝ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  w n * phase (θ * log (n:ℝ)) * (sharpTest Y d e (log ((n:ℝ)/X)) : ℂ) / n

def rationalTwist (p : ℤ) (q : ℕ) (n : ℕ) : ℂ := phase (((p:ℝ)/q) * n)

abbrev ResidueIndex (k q : ℕ) := Fin k → Fin q

def factorResidue {k q : ℕ} (r : ResidueIndex k q) (i : Fin k) (n : ℕ) : ℂ :=
  if n % q = (r i).val then 1 else 0

variable {X k q : ℕ} {δ : ℝ} {w : ℕ → ℂ}

theorem factorResidue_twist (r : ResidueIndex k q) (i : Fin k) :
    Twist q (factorResidue r i) := Twist.residue_indicator q _

private theorem rationalTwist_mod (p : ℤ) (hq : 0 < q) (n : ℕ) :
    rationalTwist p q n = rationalTwist p q (n%q) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let m : ℕ := n/q
  have hn : (n:ℝ) = (↑(n%q):ℝ) + q * (m:ℝ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have hid : ((p:ℝ)/q)*n = ((p:ℝ)/q)*(↑(n%q):ℝ) + (↑(p * (m:ℤ):ℤ):ℝ) := by
    rw [hn]
    push_cast
    field_simp
  rw [rationalTwist, hid, phase_add, prod_phase_int, mul_one]
  rfl

theorem rationalTwist_twist (p : ℤ) (hq : 0 < q) : Twist q (rationalTwist p q) := by
  refine ⟨fun n => (norm_phase _).le, ?_⟩
  intro i j hij
  rw [rationalTwist_mod p hq i, rationalTwist_mod p hq j, hij]

private theorem prod_mod_induction (s : Finset (Fin k)) (v : Fin k → ℕ) :
    (∏ i ∈ s, v i % q) ≡ (∏ i ∈ s, v i) [MOD q] := by
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact Nat.ModEq.mul (Nat.mod_mod _ _) ih

private theorem residue_expand (hq : 0 < q) (hw : Twist q w) (v : Fin k → ℕ) :
    w (∏ i, v i) = ∑ r : ResidueIndex k q, w (∏ i, (r i).val) *
      ∏ i, factorResidue r i (v i) := by
  let r₀ : ResidueIndex k q := fun i => ⟨v i % q, Nat.mod_lt _ hq⟩
  rw [sum_eq_single r₀]
  · have hid : ∀ i, factorResidue r₀ i (v i) = 1 := by
      intro i
      simp [factorResidue, r₀]
    simp only [hid, prod_const_one, mul_one]
    exact (hw.congr _ _ (prod_mod_induction _ v)).symm
  · intro r _ hr
    have h : ∃ i, v i % q ≠ (r i).val := by
      by_contra! h
      exact hr (funext fun i => Fin.ext (h i).symm)
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (f := fun l => factorResidue r l (v l)) (mem_univ i) (show factorResidue r i (v i) = 0 from if_neg hi),
      mul_zero]
  · simp

private theorem boxWeight_mul (X : ℕ) (δ : ℝ) (v : Fin k → ℕ)
    (ξ : Fin k → ℕ → ℂ) :
    boxWeight X δ (fun _ _ => 1) v * (∏ i, ξ i (v i)) = boxWeight X δ ξ v := by
  simp [boxWeight, prod_mul_distrib]

theorem smallTuple_ideal_eq (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ ≤ 0.001)
    (hX : 1 ≤ (X:ℝ)) (hq : 0 < q) (hw : Twist q w) (Y d e θ : ℝ) :
    smallTuple X δ k (idealTest X Y d e θ w) =
      ∑ r : BoxIndex k, ∑ z : ResidueIndex k q,
        w (∏ i, (z i).val) *
        boxSum X δ (lowerBox δ r) (upperBox δ r) (factorResidue z) θ (sharpTest Y d e) := by
  rw [smallTuple_full hX hδ, prodBox_partition hk hδ' hX, Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  unfold boxSum
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro v _
  rw [idealTest, residue_expand hq hw]
  simp_rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  rw [← boxWeight_mul X δ v (factorResidue z)]
  ring

end Erdos470.Elementary.Transfer
end
end

/- ## HKernel -/
section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {N T v : ℝ}

private theorem kernel_rise (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (hv : 0 < v) :
    Rise (block N T) (inc (fun i => -v * log (i:ℝ)))
      ((√v / (3*N))^2) (2*v/N) := by
  have hp : 0 < N := by linarith
  rw [div_pow, sq_sqrt hv.le, show 2*v/N = v/N^2*(3*N-N) by field_simp; ring]
  exact (db_neg_log v N (3*N) hv.le hp).rise (lt_cut N).le
    (by linarith [cut_le (hp.le.trans hT)]) (by positivity) (by positivity)

private theorem kernel_arc (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (hv : 0 < v) (hv' : v ≤ N/2) :
    Arc (block N T) (derivativeResidue (fun i => -v * log (i:ℝ)) 0) (v/(3*N)) := by
  have hp : 0 < N := by linarith
  have hq : 0 < v/(3*N) := by positivity
  have hm (i : ℕ) (hi : i ∈ block N T) :
      -(v/N) ≤ derivativeResidue (fun i => -v * log (i:ℝ)) 0 i ∧
      derivativeResidue (fun i => -v * log (i:ℝ)) 0 i ≤ -(v/(3*N)) := by
    obtain ⟨hl, hu⟩ := (mem_block hp.le (hp.le.trans hT)).mp hi
    have hs := (db_neg_log_first v N (3*N) hv.le hp).slope hl.le
      (show (i:ℝ)+1 ≤ 3*N by linarith) (by linarith)
    simpa only [derivativeResidue, inc, Int.cast_zero, sub_zero, Nat.cast_add,
      Nat.cast_one, add_sub_cancel_left, mul_one] using hs
  constructor
  · intro i hi
    obtain ⟨hl, hu⟩ := hm i hi
    rw [abs_of_neg (hu.trans_lt (neg_neg_of_pos hq))]
    exact ⟨by linarith,by linarith [show v/N ≤ 1/2 from (div_le_iff₀ hp).mpr (by linarith)]⟩
  · intro i hi j hj
    exact mul_pos_of_neg_of_neg
      ((hm _ hi).2.trans_lt (neg_neg_of_pos hq)) ((hm _ hj).2.trans_lt (neg_neg_of_pos hq))
  · intro i hi j hj hij
    exact sub_le_sub ((kernel_rise hN hT hT' hv).mono (by positivity) _ hi _ hj hij) le_rfl

private theorem kernel_lo (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (hv : 0 < v) (hv' : v ≤ N/2) :
    ‖∑ i ∈ block N T, (i:ℂ)⁻¹ * phase (-v * log (i:ℝ))‖ ≤ 21/v := by
  have hp : 0 < N := by linarith
  have h := arc_coarse (by positivity) (by positivity) (by positivity)
    (reciprocal_block_amp hp hT) (kernel_arc hN hT hT' hv hv')
  have h₁ := dyadic_card hN hT hT'
  refine h.trans ?_
  unfold block at h₁
  field_simp
  linarith

private theorem kernel_hi (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (hv : 0 < v) (hv' : N/2 ≤ v) (hv'' : v ≤ N^2) :
    ‖∑ i ∈ block N T, (i:ℂ)⁻¹ * phase (-v * log (i:ℝ))‖ ≤ 306*√v/N := by
  have hp : 0 < N := by linarith
  have hq : 0 < √v := sqrt_pos.mpr hv
  have hr : √v / (3*N) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_sqrt hv.le]
  have h := second_simple (by positivity) hr (by positivity) (by positivity) (by positivity)
    (reciprocal_block_amp hp hT) (kernel_rise hN hT hT' hv) (dyadic_card hN hT hT')
  refine h.trans ?_
  field_simp
  nlinarith [sq_sqrt hv.le]

private theorem kernel_block (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (hv : 0 ≤ v) (hv' : v ≤ N^2) :
    ‖∑ i ∈ block N T, (i:ℂ)⁻¹ * phase (-v * log (i:ℝ))‖ ≤
      42 / (1+v) + 306*√v/N := by
  have hp : 0 < N := by linarith
  by_cases h : v ≤ 1
  · refine (dyadic_trivial hN hT hT' _).trans ?_
    exact (show (3:ℝ) ≤ 42/(1+v) from (le_div_iff₀ (by positivity)).mpr (by linarith)).trans
      (le_add_of_nonneg_right (by positivity))
  have hv₀ : 0 < v := by linarith
  rcases le_total v (N/2) with hl | hu
  · refine (kernel_lo hN hT hT' hv₀ hl).trans ?_
    exact (show 21/v ≤ 42/(1+v) from (div_le_div_iff₀ hv₀ (by positivity)).mpr
      (by linarith)).trans (le_add_of_nonneg_right (by positivity))
  · exact (kernel_hi hN hT hT' hv₀ hu hv').trans (le_add_of_nonneg_left (by positivity))

theorem kernel_real (hN : 1 ≤ N) (hT : N ≤ T) (hv : |v| ≤ N^2) :
    ‖∑ n ∈ block N T, phase (v * log (n:ℝ)) / n‖ ≤
      (1 + log T / log 2) * (42 / (1+|v|)) + 2 * (306 * √|v|) / N := by
  have he : ‖∑ n ∈ block N T, phase (v * log (n:ℝ)) / n‖ =
      ‖∑ n ∈ block N T, (n:ℂ)⁻¹ * phase (-|v| * log (n:ℝ))‖ := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h, ← Complex.norm_conj (∑ n ∈ block N T, _ / _), map_sum]
      apply congrArg (fun z : ℂ => ‖z‖)
      apply sum_congr rfl
      intro n _
      rw [neg_mul, phase_neg, map_div₀, map_natCast, div_eq_mul_inv, mul_comm]
    · rw [abs_of_nonpos h, neg_neg]
      apply congrArg (fun z : ℂ => ‖z‖)
      apply sum_congr rfl
      intro n _
      rw [div_eq_mul_inv, mul_comm]
  rw [he]
  refine dyadic_sum_log (by positivity) (by positivity) hN hT ?_
  intro D L hd hl _ hl'
  exact kernel_block (hN.trans hd) hl hl' (abs_nonneg _)
    (hv.trans (pow_le_pow_left₀ (by linarith) hd _))

theorem hasProdKernel {b c : ℝ} (hb : 0.2 ≤ b) (hc : b ≤ c) : HasProdKernel b c := by
  let A := 1 + c/log 2
  have hA : 0 < A := by
    have hc₀ : 0 < c := by linarith
    unfold A
    positivity
  refine ⟨42*A + 612, by positivity, ?_⟩
  have hl : ∀ᶠ X : ℕ in atTop, 1 ≤ log (X:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hl,eventually_ge_atTop 1] with X hX hX₁
  intro u hu
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX₁
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hN := one_le_rpow hx (by linarith : 0 ≤ b)
  have hT := rpow_le_rpow_of_exponent_le hx hc
  have hv : |u| ≤ ((X:ℝ)^b)^2 := hu.trans (by
    rw [← rpow_natCast, ← rpow_mul hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx (by norm_num; linarith))
  rw [prodKernel, band_eq_block]
  refine (kernel_real hN hT hv).trans ?_
  rw [log_rpow hx₀]
  have h₁ : 1 + c*log (X:ℝ)/log 2 ≤ A * log X := by
    unfold A
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    exact add_le_add hX le_rfl
  have h₂ : 0 ≤ log (X:ℝ)/(1+|u|) := div_nonneg (by linarith) (by positivity)
  have h₃ : 0 ≤ √|u|/(X:ℝ)^b := by positivity
  calc
    _ ≤ A * log (X:ℝ) * (42/(1+|u|)) + 2 * (306 * √|u|) / (X:ℝ)^b :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity)) le_rfl
    _ = 42*A * (log (X:ℝ)/(1+|u|)) + 612 * (√|u|/(X:ℝ)^b) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg hA.le h₃]

end Erdos470.Elementary
end
end

/- ## ProdWindows -/
section

open Finset Filter Real
noncomputable section
namespace Erdos470.Elementary.Transfer

abbrev Windows := ℕ → ℝ → ℝ → ℝ → ℝ → ℂ

def GoodWindows (F : Windows) : Prop :=
  (∀ C ε : ℝ, 0 < C → 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
    ∀ Y d e θ : ℝ, (X:ℝ)^((1:ℝ)/3) ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      -C ≤ d → d ≤ e → e ≤ C → A * Y ≤ |θ| → |θ| ≤ (X:ℝ)^2 / 2 →
      ‖F X Y d e θ‖ ≤ ε) ∧
  (∀ C B ε : ℝ, 0 < C → 0 < B → 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ Y d e : ℝ, (X:ℝ)^((1:ℝ)/3) ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      -C ≤ d → d ≤ e → e ≤ C →
      ‖F X Y d e 0 - (((e-d)/B:ℝ):ℂ) * F X 1 0 B 0‖ ≤ ε)

variable {ι : Type} [Fintype ι] {F : ι → Windows} {G : Windows}
  {w : ι → ℂ} {ε : ℝ}

private theorem norm_sum_scaled (he : 0 < ε) (hw : ∀ i, ‖w i‖ ≤ 1)
    (z : ι → ℂ) (h : ∀ i, ‖z i‖ ≤ ε/((Fintype.card ι:ℝ)+1)) :
    ‖∑ i, w i * z i‖ ≤ ε := by
  have h₁ : 0 < (Fintype.card ι:ℝ)+1 := by positivity
  apply (norm_sum_le_of_le _ (n := fun _ => ε/((Fintype.card ι:ℝ)+1)) ?_).trans
  · rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ h₁]
    linarith
  · intro i _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (h i)

theorem GoodWindows.sum (hF : ∀ i, GoodWindows (F i)) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hG : ∀ᶠ X : ℕ in atTop, ∀ Y d e θ, G X Y d e θ = ∑ i, w i * F i X Y d e θ) :
    GoodWindows G := by
  constructor
  · intro C ε hC he
    have he' : 0 < ε/((Fintype.card ι:ℝ)+1) := by positivity
    choose A hA h using fun i => (hF i).1 C _ hC he'
    have hsum := sum_nonneg (s:=univ) (fun i _ => (hA i).le)
    refine ⟨(∑ i, A i)+1, by linarith, ?_⟩
    filter_upwards [eventually_all.mpr h, hG] with X h' hg
    intro Y d e θ hY hY' hd hde he'' hθ hθ'
    rw [hg]
    apply norm_sum_scaled he hw
    intro i
    have hy : 0 ≤ Y := (by positivity : 0 ≤ (X:ℝ)^((1:ℝ)/3)).trans hY
    have h₁ : A i ≤ (∑ i, A i)+1 :=
      (single_le_sum (f:=A) (fun i _ => (hA i).le) (mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)
    exact h' i Y d e θ hY hY' hd hde he''
      ((mul_le_mul_of_nonneg_right h₁ hy).trans hθ) hθ'
  · intro C B ε hC hB he
    have he' : 0 < ε/((Fintype.card ι:ℝ)+1) := by positivity
    filter_upwards [eventually_all.mpr (fun i => (hF i).2 C B _ hC hB he'),hG]
      with X h' hg
    intro Y d e hY hY' hd hde he''
    rw [hg,hg,Finset.mul_sum,← sum_sub_distrib]
    simp_rw [mul_left_comm (((e-d)/B:ℝ):ℂ), ← mul_sub]
    exact norm_sum_scaled he hw _ (fun i => h' i Y d e hY hY' hd hde he'')

theorem GoodWindows.unweighted (hF : ∀ i, GoodWindows (F i))
    (hG : ∀ᶠ X : ℕ in atTop, ∀ Y d e θ, G X Y d e θ = ∑ i, F i X Y d e θ) :
    GoodWindows G := by
  apply GoodWindows.sum hF (w:=fun _ => 1) (fun _ => norm_one.le)
  simpa only [one_mul] using hG

variable {X k q : ℕ} {δ : ℝ} {a b : Fin k → ℝ} {ξ : Fin k → ℕ → ℂ}

def boxWindows (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ) : Windows :=
  fun X Y d e θ => boxSum X δ a b ξ θ (sharpTest Y d e)

private theorem boxWindows_zero (hk : 0 < k) (hb : (∑ i, b i) ≤ 0.999)
    (hX : 1 ≤ X) {C Y d : ℝ} (hw : 1000*C ≤ log (X:ℝ)) (hC : 0 ≤ C)
    (hY : 1 ≤ Y) (hd : -C ≤ d) (e θ : ℝ) :
    boxWindows δ a b ξ X Y d e θ = 0 := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hl : 0 ≤ log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hdy : -C ≤ d/Y := (le_div_iff₀ (by linarith : 0 < Y)).mpr (by nlinarith)
  rw [boxWindows, boxSum_band_eq hk hX]
  apply sum_eq_zero
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos hn
  have h : log ((n:ℝ)/X) ≤ d/Y := by
    rw [Real.log_div hn'.ne' hx.ne']
    linarith [prod_band_log_le hX hn, mul_le_mul_of_nonneg_right hb hl]
  simp [sharpTest, not_lt.mpr h]

private theorem goodWindows_zero (hk : 0 < k) (hb : (∑ i, b i) ≤ 0.999) :
    GoodWindows (boxWindows δ a b ξ) := by
  constructor
  · intro C ε hC he
    refine ⟨1,one_pos,?_⟩
    filter_upwards [eventually_ge_atTop 1,
      prod_nat_log_atTop.eventually (eventually_ge_atTop (1000*C))] with X hX hw
    intro Y d e θ hY _ hd _ _ _ _
    have hy : 1 ≤ Y :=
      (Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)).trans hY
    rw [boxWindows_zero hk hb hX hw hC.le hy hd, norm_zero]
    exact he.le
  · intro C B ε hC hB he
    filter_upwards [eventually_ge_atTop 1,
      prod_nat_log_atTop.eventually (eventually_ge_atTop (1000*C))] with X hX hw
    intro Y d e hY _ hd _ _
    have hy : 1 ≤ Y :=
      (Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)).trans hY
    rw [boxWindows_zero hk hb hX hw hC.le hy hd,
      boxWindows_zero hk hb hX hw hC.le le_rfl (neg_nonpos.mpr hC.le),
      mul_zero, sub_zero, norm_zero]
    exact he.le

def AllProdLarge : Prop :=
  ∀ {q : ℕ} {δ a b : ℝ} {ξ : ℕ → ℂ}, 0 < q → 0 < δ → δ ≤ a → a < b → b ≤ 0.4 →
    Twist q ξ → HasProdLarge δ a b ξ

theorem goodWindows_residue (hLarge : AllProdLarge)
    (hk : 0 < k) (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ) (hδ' : δ ≤ 0.001)
    (hq : 0 < q) (r : BoxIndex k) (z : ResidueIndex k q) :
    GoodWindows (boxWindows δ (lowerBox δ r) (upperBox δ r) (factorResidue z)) := by
  by_cases hA : 0.998 ≤ ∑ i, lowerBox δ r i
  · exact hasSharpBox (largeBox_three hk hδ' r hA) hK hδ
      (lowerBox_le hk hδ' r) (lowerBox_lt_upper hk hδ' r) (upperBox_le hk hδ' r) hA
      (fun i => (factorResidue_twist z i).bound)
      (fun _ _ hb _ hc => hasProdKernel hb hc)
      (fun i => hLarge hq hδ (lowerBox_le hk hδ' r i) (lowerBox_lt_upper hk hδ' r i)
        (upperBox_le hk hδ' r i) (factorResidue_twist z i))
  · exact goodWindows_zero hk (upperBox_sum hk hδ r (not_le.mp hA))

theorem goodWindows_ideal (hLarge : AllProdLarge) (hk : 0 < k)
    (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ) (hδ' : δ ≤ 0.001) (hq : 0 < q)
    {f : ℕ → ℂ} (hf : Twist q f) :
    GoodWindows (fun X Y d e θ => smallTuple X δ k (idealTest X Y d e θ f)) := by
  let F (r : BoxIndex k) (z : ResidueIndex k q) :=
    boxWindows δ (lowerBox δ r) (upperBox δ r) (factorResidue z)
  let G (r : BoxIndex k) : Windows := fun X Y d e θ =>
    ∑ z : ResidueIndex k q, f (∏ i, (z i).val) * F r z X Y d e θ
  have hG (r : BoxIndex k) : GoodWindows (G r) :=
    GoodWindows.sum (F:=F r) (goodWindows_residue hLarge hk hK hδ hδ' hq r)
      (w:=fun z => f (∏ i, (z i).val)) (fun z => hf.bound _) (Eventually.of_forall
        fun _ _ _ _ _ => rfl)
  apply GoodWindows.unweighted hG
  filter_upwards [eventually_ge_atTop 1] with X hX
  exact smallTuple_ideal_eq hk hδ hδ' (by exact_mod_cast hX) hq hf

end Erdos470.Elementary.Transfer
end
end

/- ## ProdLocal -/
section

open Finset Filter Real
noncomputable section
namespace Erdos470.Elementary.Transfer

def windowY (X H : ℕ) : ℝ := (X:ℝ) / H
def logEnd (X H t : ℕ) : ℝ := windowY X H * log ((t:ℝ)/X)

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

private theorem local_log_aux {z : ℝ} (hz : |z| ≤ 1/2) (m : ℕ) :
    |(∑ i ∈ range m, z ^ (i+1) / ((i:ℝ)+1)) + log (1-z)| ≤ 2 * |z|^(m+1) := by
  apply (Real.abs_log_sub_add_sum_range_le (by linarith : |z| < 1) m).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-|z|)]
  nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ |z|^(m+1) by positivity)]

private theorem local_log0 {z : ℝ} (hz : |z| ≤ 1/2) :
    |log (1+z)| ≤ 2 * |z| := by
  simpa using local_log_aux (z:=-z) (by rwa [abs_neg]) 0

private theorem local_log1 {z : ℝ} (hz : |z| ≤ 1/2) :
    |log (1+z) - z| ≤ 2 * |z|^2 := by
  have h := local_log_aux (z:=-z) (by rwa [abs_neg]) 1
  simpa [sub_eq_add_neg,add_comm] using h

theorem local_log2 {z : ℝ} (hz : |z| ≤ 1/2) :
    |log (1+z) - z + z^2/2| ≤ 2 * |z|^3 := by
  have h := local_log_aux (z:=-z) (by rwa [abs_neg]) 2
  norm_num [sum_range_succ] at h
  exact (by congr 1; ring : |log (1+z) - z + z^2/2| = |-z + z^2/2 + log (1+z)|).le.trans h

namespace ShortWindow

variable (h : ShortWindow X H u v e)
include h

theorem xone : 1 ≤ (X:ℝ) := by
  have := h.xlarge
  exact_mod_cast (show 1 ≤ X by omega)

theorem xpos : 0 < (X:ℝ) := zero_lt_one.trans_le h.xone

theorem ypositive : 0 < windowY X H := div_pos h.xpos h.hpos

theorem xposNat : 0 < X := Nat.cast_pos.mp h.xpos

theorem endpoints (hn : n ∈ Icc u v) : |(n:ℝ)-X| ≤ 4*H := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  have h₁ : X ≤ n + 4*H := by have := h.left; omega
  have h₂ : n ≤ X + 4*H := hr.trans h.right
  have h₁' : (X:ℝ) ≤ n + 4*H := by exact_mod_cast h₁
  have h₂' : (n:ℝ) ≤ X + 4*H := by exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem point_lower (hn : n ∈ Icc u v) : (X:ℝ)/2 ≤ n := by
  linarith [(abs_le.mp (h.endpoints hn)).1,h.small]

theorem point_pos (hn : n ∈ Icc u v) : 0 < (n:ℝ) :=
  (half_pos h.xpos).trans_le (h.point_lower hn)

theorem width : (v:ℝ) - u ≤ 8*H := by
  have h₁ := abs_le.mp (h.endpoints (left_mem_Icc.mpr h.order))
  have h₂ := abs_le.mp (h.endpoints (right_mem_Icc.mpr h.order))
  linarith

theorem count : ((Ioc u v).card:ℝ) ≤ 8*H := by
  rw [Nat.card_Ioc, Nat.cast_sub h.order]
  exact h.width

theorem normalized (hn : n ∈ Icc u v) : |((n:ℝ)-X)/X| ≤ 4*H/X := by
  rw [abs_div, abs_of_pos h.xpos]
  exact div_le_div_of_nonneg_right (h.endpoints hn) h.xpos.le

theorem half_bound (hn : n ∈ Icc u v) : |((n:ℝ)-X)/X| ≤ 1/2 := by
  apply (h.normalized hn).trans
  rw [div_le_iff₀ h.xpos]
  linarith [h.small]

theorem logEnd_abs (hn : n ∈ Icc u v) : |logEnd X H n| ≤ 8 := by
  have hx := h.xpos
  have hh := h.hpos
  have h₁ := local_log0 (h.half_bound hn)
  rw [show 1 + ((n:ℝ)-X)/X = (n:ℝ)/X by field_simp; ring] at h₁
  rw [logEnd, abs_mul, abs_of_pos h.ypositive]
  exact (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left (h.normalized hn) (by norm_num))) h.ypositive.le).trans_eq
      (by unfold windowY; field_simp; ring)

theorem logEnd_left : -8 ≤ logEnd X H u :=
  (abs_le.mp (h.logEnd_abs (left_mem_Icc.mpr h.order))).1

theorem logEnd_right : logEnd X H v ≤ 8 :=
  (abs_le.mp (h.logEnd_abs (right_mem_Icc.mpr h.order))).2

theorem logEnd_le : logEnd X H u ≤ logEnd X H v := by
  apply mul_le_mul_of_nonneg_left _ h.ypositive.le
  exact Real.log_le_log (div_pos (h.point_pos (left_mem_Icc.mpr h.order)) h.xpos)
    (div_le_div_of_nonneg_right (by exact_mod_cast h.order) h.xpos.le)

theorem logEnd_close (hn : n ∈ Icc u v) :
    |logEnd X H n - ((n:ℝ) - X) / H| ≤ 32 * (H:ℝ)/X := by
  have hx := h.xpos
  have hh := h.hpos
  have h₁ := local_log1 (h.half_bound hn)
  rw [show 1 + ((n:ℝ)-X)/X = (n:ℝ)/X by field_simp; ring] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (h.normalized hn) 2
  rw [logEnd, show ((n:ℝ)-X)/H = windowY X H * (((n:ℝ)-X)/X) by
    unfold windowY; field_simp, ← mul_sub, abs_mul, abs_of_pos h.ypositive]
  exact (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    h.ypositive.le).trans_eq (by unfold windowY; field_simp; ring)

theorem logEnd_width :
    |((v:ℝ)-u)/H - (logEnd X H v - logEnd X H u)| ≤ 64 * (H:ℝ)/X := by
  have h₁ := abs_le.mp (h.logEnd_close (left_mem_Icc.mpr h.order))
  have h₂ := abs_le.mp (h.logEnd_close (right_mem_Icc.mpr h.order))
  simp only [sub_div,mul_div_assoc] at h₁ h₂ ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ShortWindow
end Erdos470.Elementary.Transfer
end
end

/- ## ProdPhase -/
section

open Finset Filter Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer

def shortFreq (X : ℕ) (c β : ℝ) := (β-c)*X
def logPhase (X : ℕ) (c β : ℝ) (n : ℕ) :=
  phase (c*((n:ℝ)-X) + shortFreq X c β * log ((n:ℝ)/X))

def shortRotation (X : ℕ) (c β : ℝ) :=
  phase (-c*X - shortFreq X c β * log (X:ℝ))

def phaseCost (T c : ℝ) := 2 * π * (136*T + 128*|c|)

variable {X H u v n : ℕ} {e T c β : ℝ}

theorem phaseCost_nonneg (hT : 0 ≤ T) (c : ℝ) : 0 ≤ phaseCost T c := by
  unfold phaseCost
  positivity

private theorem local_phase_lipschitz (x y : ℝ) :
    ‖phase x - phase y‖ ≤ 2*π*|x-y| := by
  have hid : phase x - phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [hid, norm_mul, norm_phase, mul_one]
  exact norm_phase_sub_one_le _

theorem logPhase_eq (hX : 0 < X) (hn : 0 < n) (c β : ℝ) :
    logPhase X c β n =
      shortRotation X c β * (phase (c*n) * phase (shortFreq X c β * log (n:ℝ))) := by
  rw [logPhase, shortRotation, ← phase_add, ← phase_add,
    Real.log_div (by positivity) (by positivity)]
  congr 1
  ring

namespace ShortWindow

variable (h : ShortWindow X H u v e)
include h

private theorem phase_error_arg (hT : 0 ≤ T) (hβ : |β| ≤ T * H / X)
    (hn : n ∈ Ioc u v) (c : ℝ) :
    |c * ((n:ℝ)-X)^2 / (2*X) + β*((n:ℝ)-X) -
      (c*((n:ℝ)-X) + shortFreq X c β * log ((n:ℝ)/X))| ≤
      (136*T + 128*|c|) * ((H:ℝ)^3/(X:ℝ)^2) := by
  have hx := h.xpos
  have hh := h.hpos
  have hn' := Ioc_subset_Icc_self hn
  let z := ((n:ℝ)-X) / X
  have hz : 1 + z = (n:ℝ)/X := by unfold z; field_simp; ring
  let R := log ((n:ℝ)/X) - z + z^2/2
  have hR : |R| ≤ 2*(4*(H:ℝ)/X)^3 := by
    have h₁ := local_log2 (h.half_bound hn')
    rw [hz] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (h.normalized hn') _) (by norm_num))
  have hβ' : |β| ≤ T := by
    apply hβ.trans
    rw [div_le_iff₀ hx]
    exact mul_le_mul_of_nonneg_left (by linarith [h.small]) hT
  have hβc : |β-c| ≤ T+|c| := (abs_sub _ _).trans (add_le_add hβ' le_rfl)
  have hid :
      c * ((n:ℝ)-X)^2 / (2*X) + β*((n:ℝ)-X) -
      (c*((n:ℝ)-X) + shortFreq X c β * log ((n:ℝ)/X)) =
      β*((n:ℝ)-X)^2 / (2*X) - (β-c)*X*R := by
    unfold R z shortFreq
    field_simp
    ring
  rw [hid]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 2*(X:ℝ)),
    abs_mul, abs_mul, abs_of_pos hx]
  have h₁ := div_le_div_of_nonneg_right
    (mul_le_mul hβ (pow_le_pow_left₀ (abs_nonneg _) (h.endpoints hn') 2)
      (by positivity) (by positivity)) (show 0 ≤ 2*(X:ℝ) by positivity)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right hβc hx.le) hR
    (abs_nonneg _) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by field_simp; ring)

theorem phase_error (hT : 0 ≤ T) (hβ : |β| ≤ T * H / X)
    (hn : n ∈ Ioc u v) (c : ℝ) :
    ‖shortPhase X c β n - logPhase X c β n‖ ≤ phaseCost T c * (X:ℝ)^(-(3*e)) := by
  apply (local_phase_lipschitz _ _).trans
  rw [phaseCost, mul_assoc (2*π)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (h.phase_error_arg hT hβ hn c).trans (mul_le_mul_of_nonneg_left h.cubic (by positivity))

theorem weight_error (hn : n ∈ Ioc u v) :
    |1 - (X:ℝ)/n| ≤ 8*(X:ℝ)^(-(3*e)) := by
  have hx := h.xpos
  have hn' := h.point_pos (Ioc_subset_Icc_self hn)
  have hl := h.point_lower (Ioc_subset_Icc_self hn)
  rw [show 1 - (X:ℝ)/n = ((n:ℝ)-X)/n by
    rw [sub_div, div_self hn'.ne'], abs_div, abs_of_pos hn']
  apply le_trans _ (mul_le_mul_of_nonneg_left h.tiny (by norm_num : (0:ℝ) ≤ 8))
  rw [← mul_div_assoc, div_le_div_iff₀ hn' hx]
  exact (mul_le_mul_of_nonneg_right (h.endpoints (Ioc_subset_Icc_self hn)) hx.le).trans
    (by nlinarith [mul_le_mul_of_nonneg_left hl h.hpos.le])

end ShortWindow

private theorem freq_lower {A : ℝ} (hx : 0 < (X:ℝ)) (hh : 0 < (H:ℝ))
    (h : A ≤ |β-c| * H) : A * windowY X H ≤ |shortFreq X c β| := by
  rw [shortFreq, abs_mul, abs_of_pos hx, windowY, ← mul_div_assoc, div_le_iff₀ hh]
  exact (mul_le_mul_of_nonneg_right h hx.le).trans_eq (by ring)

theorem eventually_shortFreq {A : ℝ} (he : 0 < e) (hT : 0 ≤ T) (c : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, ∀ β : ℝ, ShortWindow X H u v e →
      |β| ≤ T * H / X → (c ≠ 0 ∨ A ≤ |β| * H) →
      A * windowY X H ≤ |shortFreq X c β| ∧ |shortFreq X c β| ≤ (X:ℝ)^2 / 2 := by
  have h₁ : ∀ᶠ X : ℕ in atTop, c ≠ 0 →
      T * (X:ℝ)^(-(3*e)) ≤ |c|/2 ∧ A ≤ |c|/2 * (X:ℝ)^(0.665:ℝ) := by
    by_cases hc : c = 0
    · exact Eventually.of_forall fun _ h => (h hc).elim
    have hpos : 0 < |c|/2 := half_pos (abs_pos.mpr hc)
    filter_upwards [(ProdSlow.const T).neg_power_bound (by positivity : 0 < 3*e) hpos,
      ((prod_nat_rpow_atTop (by norm_num : (0:ℝ) < 0.665)).const_mul_atTop hpos).eventually
        (eventually_ge_atTop A)] with X hh₁ hh₂
    exact fun _ => ⟨hh₁, hh₂⟩
  filter_upwards [h₁, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*(T+|c|)))] with X hc hx
  intro H u v β h hβ hcase
  have hx' := h.xpos
  constructor
  · apply freq_lower hx' h.hpos
    by_cases hz : c = 0
    · rw [hz,sub_zero]
      exact hcase.resolve_left (not_not.mpr hz)
    obtain ⟨hT₁,hA⟩ := hc hz
    have hβ' : |β| ≤ |c|/2 := by
      rw [mul_div_assoc] at hβ
      exact hβ.trans ((mul_le_mul_of_nonneg_left h.tiny hT).trans hT₁)
    have hgap : |c|/2 ≤ |β-c| := by
      have h₀ := abs_sub_abs_le_abs_sub c β
      rw [abs_sub_comm] at h₀
      linarith
    exact hA.trans (mul_le_mul hgap h.lower (by positivity) (abs_nonneg _))
  · rw [shortFreq, abs_mul, abs_of_pos hx']
    have hβ' : |β| ≤ T := by
      apply hβ.trans
      rw [div_le_iff₀ hx']
      exact mul_le_mul_of_nonneg_left (by linarith [h.small,h.hpos]) hT
    have hgap : |β-c| ≤ (X:ℝ)/2 := by linarith [abs_sub β c]
    exact (mul_le_mul_of_nonneg_right hgap hx'.le).trans_eq (by ring)

end Erdos470.Elementary.Transfer
end
end

/- ## ProdApprox -/
section

open Finset Filter Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer

def idealShort (X H u v : ℕ) (c β : ℝ) (n : ℕ) :=
  shortRotation X c β * idealTest X (windowY X H) (logEnd X H u) (logEnd X H v)
    (shortFreq X c β) (fun m => phase (c*m)) n

variable {X H u v n : ℕ} {e T c β B : ℝ}

theorem idealBroad_eq (hX : 0 < X) (B : ℝ) :
    idealTest X 1 0 B 0 (fun _ => 1) = broad X B := by
  funext n
  by_cases hn : n = 0
  · subst n
    simp [idealTest,broad]
  have hx : 0 < (X:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hiff : 0 / (1:ℝ) < log ((n:ℝ)/X) ∧ log ((n:ℝ)/X) ≤ B/1 ↔
      n ∈ Ioc X ⌊exp B * (X:ℝ)⌋₊ := by
    rw [zero_div, div_one, Real.log_pos_iff (div_pos hn' hx).le,
      Real.log_le_iff_le_exp (div_pos hn' hx), one_lt_div hx, div_le_iff₀ hx,
      mem_Ioc, Nat.le_floor_iff (by positivity)]
    exact and_congr Nat.cast_lt Iff.rfl
  simp only [idealTest, sharpTest, hiff, broad]
  split <;> simp

theorem idealShort_zero (X H u v : ℕ) :
    idealShort X H u v 0 0 = idealTest X (windowY X H) (logEnd X H u) (logEnd X H v)
      0 (fun _ => 1) := by
  funext n
  simp [idealShort,shortRotation,shortFreq,idealTest]

theorem idealShort_norm (X H u v k : ℕ) (δ c β : ℝ) :
    ‖smallTuple X δ k (idealShort X H u v c β)‖ =
      ‖smallTuple X δ k (idealTest X (windowY X H) (logEnd X H u) (logEnd X H v)
        (shortFreq X c β) (fun n => phase (c*n)))‖ := by
  unfold idealShort
  rw [smallTuple_mul, norm_mul, shortRotation, norm_phase, one_mul]

namespace ShortWindow

variable (h : ShortWindow X H u v e)
include h

theorem logEnd_iff (hn : 0 < n) :
    (logEnd X H u / windowY X H < log ((n:ℝ)/X) ∧
      log ((n:ℝ)/X) ≤ logEnd X H v / windowY X H) ↔ n ∈ Ioc u v := by
  have hu := h.point_pos (left_mem_Icc.mpr h.order)
  have hv := h.point_pos (right_mem_Icc.mpr h.order)
  have hn' : 0 < (n:ℝ) := by positivity
  have hy := h.ypositive
  rw [logEnd, logEnd, mul_div_cancel_left₀ _ hy.ne', mul_div_cancel_left₀ _ hy.ne',
    Real.log_lt_log_iff (div_pos hu h.xpos) (div_pos hn' h.xpos),
    Real.log_le_log_iff (div_pos hn' h.xpos) (div_pos hv h.xpos),
    div_lt_div_iff_of_pos_right h.xpos, div_le_div_iff_of_pos_right h.xpos, mem_Ioc]
  exact and_congr Nat.cast_lt Nat.cast_le

theorem idealShort_eq (n : ℕ) (c β : ℝ) :
    idealShort X H u v c β n =
      if n ∈ Ioc u v then logPhase X c β n * (((X:ℝ)/n:ℝ):ℂ) / H else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [idealShort,idealTest]
  have hp := Nat.pos_of_ne_zero hn
  simp only [idealShort,idealTest,sharpTest,h.logEnd_iff hp]
  split
  · rw [logPhase_eq h.xposNat hp]
    unfold windowY
    push_cast
    ring
  · simp

theorem short_error (hT : 0 ≤ T) (hβ : |β| ≤ T * H / X)
    (c : ℝ) (n : ℕ) :
    ‖short X H u v c β n - idealShort X H u v c β n‖ ≤
      (phaseCost T c + 8) * (X:ℝ)^(-(3*e)) / H := by
  have hpc := phaseCost_nonneg hT c
  rw [short,h.idealShort_eq]
  split
  · rename_i hn
    rw [← sub_div, norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ h.hpos.le
    have h₁ : ‖logPhase X c β n - logPhase X c β n * (((X:ℝ)/n:ℝ):ℂ)‖ ≤
        8*(X:ℝ)^(-(3*e)) := by
      calc
        _ = ‖logPhase X c β n * ((1 - (X:ℝ)/n : ℝ):ℂ)‖ := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one]
        _ ≤ _ := by
          rw [norm_mul, logPhase, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact h.weight_error hn
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (logPhase X c β n) _).trans
      (add_le_add (h.phase_error hT hβ hn c) h₁)
  · rw [sub_zero,norm_zero]
    positivity

theorem short_exact_outside (hn : n ∉ Ioc u v) (c β : ℝ) :
    short X H u v c β n - idealShort X H u v c β n = 0 := by
  rw [short,h.idealShort_eq,if_neg hn,if_neg hn,sub_zero]

end ShortWindow
end Erdos470.Elementary.Transfer
end
end

/- ## ProdTransfer -/
section

open Finset Filter Real
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog

variable {k X H u v : ℕ} {δ e B T ε : ℝ}

private def smallTapes (X : ℕ) (δ : ℝ) (k : ℕ) :=
  tapes ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.4:ℝ)⌋₊ (Fin k)

private theorem smallTapes_card (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℕ, 2 ≤ X → ∀ n : ℕ,
      ((fiber (smallTapes X δ k) n).card : ℝ) ≤ M := by
  obtain ⟨C,hC⟩ := divisor_bound hδ (0.4 * k)
  refine ⟨(C:ℝ)^k, by positivity, ?_⟩
  intro X hX n
  by_cases h : (fiber (smallTapes X δ k) n).Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨ht,hprod⟩ := mem_filter.mp hv
    subst n
    have hsize : ((∏ i, v i : ℕ):ℝ) ≤ (X:ℝ)^((0.4:ℝ)*k) := by
      rw [Nat.cast_prod,Real.rpow_mul_natCast (by positivity)]
      calc
        _ ≤ ∏ _ : Fin k, (X:ℝ)^(0.4:ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro i _
          exact (Nat.cast_le.mpr (mem_choices.mp (mem_tapes.mp ht i)).2.1).trans
            (Nat.floor_le (by positivity))
        _ = _ := by simp
    have h₁ := hC X hX _ hsize (tape_rough ht)
    have h₂ := fiber_bound (z:=⌊(X:ℝ)^δ⌋₊) (N:=⌊(X:ℝ)^(0.4:ℝ)⌋₊)
      (S:=smallTapes X δ k) (Subset.refl _) (∏ i, v i)
    rw [Fintype.card_fin] at h₂
    exact_mod_cast h₂.trans (Nat.pow_le_pow_left h₁ k)
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    positivity

theorem smallTuple_count (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℕ, 2 ≤ X → ∀ (S : Finset ℕ) (F : ℕ → ℂ) (V : ℝ),
      0 ≤ V → (∀ n ∉ S, F n = 0) → (∀ n ∈ S, ‖F n‖ ≤ V) →
      ‖smallTuple X δ k F‖ ≤ log (X:ℝ) * M * (S.card * V) := by
  obtain ⟨M,hM,hC⟩ := smallTapes_card hδ k
  refine ⟨M,hM,?_⟩
  intro X hX S F V hV hF hV'
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hl := Real.log_nonneg hx
  let T := smallTapes X δ k
  let g (v : Fin k → ℕ) := ∏ i, v i
  have hid : multilinear ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.4:ℝ)⌋₊ k F =
      ∑ n ∈ S, ((fiber T n).card:ℂ) * F n := by
    have hsum := sum_fiberwise_eq_sum_filter T S g (fun v => F (g v))
    rw [sum_subset (filter_subset _ T)
      (fun v hv h => hF _ (fun hn => h (mem_filter.mpr ⟨hv,hn⟩)))] at hsum
    rw [← show (∑ v ∈ T, F (g v)) = multilinear ⌊(X:ℝ)^δ⌋₊
      ⌊(X:ℝ)^(0.4:ℝ)⌋₊ k F from rfl, ← hsum]
    apply sum_congr rfl
    intro n _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ hv => congrArg F (mem_filter.mp hv).2
  rw [smallTuple,hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl
  have hpt n (hn : n ∈ S) : ‖((fiber T n).card:ℂ) * F n‖ ≤ M*V := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (hC X hX n) (hV' n hn) (norm_nonneg _) hM
  exact (norm_sum_le_of_le S hpt).trans_eq (by rw [sum_const,nsmul_eq_mul]; ring)

theorem smallTuple_short_error (hδ : 0 < δ) (k : ℕ) (he : 0 < e)
    (hT : 0 ≤ T) (c : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, ∀ β : ℝ, ShortWindow X H u v e →
      |β| ≤ T*H/X →
      ‖smallTuple X δ k (short X H u v c β) - smallTuple X δ k (idealShort X H u v c β)‖ ≤ ε := by
  obtain ⟨M,hM,hcount⟩ := smallTuple_count hδ k
  have hs : ProdSlow (fun X => log (X:ℝ) * M * (8 * (phaseCost T c + 8))) :=
    (ProdSlow.logarithm.mul (ProdSlow.const _)).mul (ProdSlow.const _)
  filter_upwards [hs.neg_power_bound (show 0 < 3*e by positivity) hε] with X h
  intro H u v β hw hβ
  have hp := phaseCost_nonneg hT c
  have hh := hw.hpos
  have hl := Real.log_nonneg hw.xone
  have hid : smallTuple X δ k (short X H u v c β) - smallTuple X δ k (idealShort X H u v c β) =
      smallTuple X δ k (fun n => short X H u v c β n - idealShort X H u v c β n) := by
    simpa using (smallTuple_sub_mul X δ k (short X H u v c β) (idealShort X H u v c β) 1).symm
  rw [hid]
  apply (hcount X hw.xlarge (Ioc u v) _
    ((phaseCost T c + 8) * (X:ℝ)^(-(3*e)) / H) (by positivity)
    (fun n hn => hw.short_exact_outside hn c β) (fun n _ => hw.short_error hT hβ c n)).trans
  apply le_trans _ h
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw.count (by positivity)) (by positivity)).trans_eq
      (by field_simp)

theorem smallTuple_broad_bound (hδ : 0 < δ) (k : ℕ) (B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℕ, 2 ≤ X →
      ‖smallTuple X δ k (broad X B)‖ ≤ log (X:ℝ) * M := by
  obtain ⟨M,hM,hcount⟩ := smallTuple_count hδ k
  refine ⟨M * exp B, by positivity, ?_⟩
  intro X hX
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hl := Real.log_nonneg hx
  let S := Ioc X ⌊exp B * (X:ℝ)⌋₊
  have h₁ n (hn : n ∈ S) : ‖broad X B n‖ ≤ 1 / (X:ℝ) := by
    rw [broad,if_pos hn,norm_div,norm_one,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left zero_le_one hx₀ (Nat.cast_le.mpr (mem_Ioc.mp hn).1.le)
  have h₂ : (S.card:ℝ) ≤ exp B * (X:ℝ) := by
    unfold S
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  apply (hcount X hX S _ _ (by positivity : 0 ≤ 1/(X:ℝ))
    (fun n hn => if_neg hn) h₁).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (by positivity))
    (by positivity)).trans_eq (by field_simp)

theorem smallTuple_broad_error (hδ : 0 < δ) (k : ℕ) (he : 0 < e)
    (hB : 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, ShortWindow X H u v e →
      ‖((((v:ℝ)-u)/(H*B):ℝ):ℂ) * smallTuple X δ k (broad X B) -
        (((logEnd X H v-logEnd X H u)/B:ℝ):ℂ) * smallTuple X δ k (broad X B)‖ ≤ ε := by
  obtain ⟨M,hM,hbound⟩ := smallTuple_broad_bound hδ k B
  have hs : ProdSlow (fun X => 64 * (log (X:ℝ)*M)) :=
    (ProdSlow.const _).mul (ProdSlow.logarithm.mul (ProdSlow.const _))
  filter_upwards [hs.neg_power_bound (show 0 < 3*e by positivity) hε] with X h
  intro H u v hw
  have hc : |((v:ℝ)-u)/(H*B) - (logEnd X H v-logEnd X H u)/B| ≤ 64 * (X:ℝ)^(-(3*e)) := by
    rw [show ((v:ℝ)-u)/(H*B) = ((v:ℝ)-u)/H/B by ring, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < B)]
    apply (div_le_self (abs_nonneg _) hB).trans
    apply hw.logEnd_width.trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw.tiny (by norm_num)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul hc (hbound X hw.xlarge) (norm_nonneg _) (by positivity)).trans
    (le_trans (by ring_nf; exact le_rfl) h)

end Erdos470.Elementary.Transfer
end
end

/- ## ProdSmall -/
section

open Finset Filter Real
noncomputable section
namespace Erdos470.Elementary.Transfer

private theorem index_size {k K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hK : (K:ℝ)*δ = 2) (hk : k < K) : ((k+1:ℕ):ℝ)*δ ≤ 2 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_iff.mpr hk)) hδ.le).trans_eq hK

private theorem compare_triangle {P Q R S : ℂ} {ε : ℝ}
    (h₁ : ‖P-Q‖ ≤ ε/3) (h₂ : ‖R-S‖ ≤ ε/3) (h₃ : ‖Q-S‖ ≤ ε/3) :
    ‖P-R‖ ≤ ε := by
  have h : P-R = (P-Q) - (R-S) + (Q-S) := by ring
  rw [h]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

theorem smallComparison (hLarge : AllProdLarge) : SmallComparison := by
  intro δ e B ε K k hδ hδ' hK hk he he' hB hε
  have hε' : 0 < ε/3 := by positivity
  have hB' : 0 < B := by linarith
  have hgood := goodWindows_ideal hLarge (Nat.succ_pos k)
    (index_size hδ hK hk) hδ hδ' (by decide : 0 < 1) (Twist.one 1)
  have hcmp := hgood.2 8 B _ (by norm_num) hB' hε'
  filter_upwards [eventually_shortWindow he he', hcmp,
    smallTuple_short_error hδ (k+1) he (by norm_num : (0:ℝ) ≤ 0) 0 hε',
    smallTuple_broad_error hδ (k+1) he hB hε'] with X hw hA hs hb
  intro H u v hl
  have h := hw H u v hl
  have h₁ := hs H u v 0 h (by simp)
  have h₂ := hb H u v h
  have h₃ := hA _ _ _ h.ylo h.yhi h.logEnd_left h.logEnd_le h.logEnd_right
  rw [← idealShort_zero, idealBroad_eq h.xposNat] at h₃
  rw [← norm_smallTuple h.xposNat]
  unfold compareTest
  rw [smallTuple_sub_mul]
  exact compare_triangle h₁ h₂ h₃

theorem smallOscillation (hLarge : AllProdLarge) : SmallOscillation := by
  intro δ e T ε K k hδ hδ' hK hk he he' hT hε p q hq
  have hT' : 0 ≤ T := by linarith
  have hq' : 0 < q := hq
  have hgood := goodWindows_ideal hLarge (Nat.succ_pos k) (index_size hδ hK hk)
    hδ hδ' hq' (rationalTwist_twist p hq')
  obtain ⟨A,hA,hosc⟩ := hgood.1 8 _ (by norm_num) (half_pos hε)
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  filter_upwards [eventually_shortWindow he he', hosc,
    eventually_shortFreq (A:=A) he hT' ((p:ℝ)/q),
    smallTuple_short_error hδ (k+1) he hT' ((p:ℝ)/q) (half_pos hε)] with X hw hA' hf hs
  intro H u v β hl hβ hcase
  have h := hw H u v hl
  have hcase' : (p:ℝ)/q ≠ 0 ∨ A ≤ |β| * H := by
    rcases hcase with hp|hp
    · exact Or.inl (div_ne_zero (Int.cast_ne_zero.mpr hp) (by positivity))
    · exact Or.inr ((le_max_right 1 A).trans hp)
  have ⟨hf₁,hf₂⟩ := hf H u v β h hβ hcase'
  have h₁ := hs H u v β h hβ
  have h₂ := hA' _ _ _ _ h.ylo h.yhi h.logEnd_left h.logEnd_le h.logEnd_right hf₁ hf₂
  rw [← norm_smallTuple h.xposNat]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ ?_).trans_eq (add_halves ε))
  rw [idealShort_norm]
  exact h₂

end Erdos470.Elementary.Transfer
end
end

/- ## HAbel -/
section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {a b : ℕ} {A : ℝ}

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

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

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

end Erdos470.Elementary
end
end

/- ## HUpper -/
section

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

theorem harmonic_upper_self (hδ : 0 < δ) (ha : δ ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∃ R c,
      HarmonicUpper X ⌊(X:ℝ)^δ⌋₊ a B R c := by
  obtain ⟨K,hK,h⟩ := harmonic_upper
  have hk : 0 < K := by linarith
  refine ⟨K/δ,by positivity,?_⟩
  filter_upwards [h δ δ hδ le_rfl,eventually_ge_atTop 1] with X hX hx
  obtain ⟨R,c,hc⟩ := hX
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  refine ⟨R,c,hc.level.trans ?_,hc.upper,hc.mass,hc.bound,hc.mean⟩
  exact rpow_le_rpow_of_exponent_le hx' (by linarith)

theorem harmonic_kernel (hδ : 0 < δ) (ha : δ ≤ a) (hab : a ≤ b) :
    ∃ H D κ : ℝ, 0 < H ∧ 0 < D ∧ 0 < κ ∧
      ∀ᶠ X : ℕ in atTop, ∃ w : ℕ → ℝ,
        (∀ n, 0 ≤ w n) ∧ (∀ n, rho ⌊(X:ℝ)^δ⌋₊ n / n ≤ w n) ∧
        (∑ n ∈ band X a b, w n) ≤ H ∧
        ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
          ‖∑ n ∈ band X a b, (w n:ℂ) * phase (v * log (n:ℝ))‖ ≤
            D / (1 + log (X:ℝ)*|v|) + (X:ℝ)^(-κ) := by
  obtain ⟨B,hB,h⟩ := harmonic_upper_self hδ ha
  have ha' := hδ.trans_le ha
  have hb := ha'.trans_le hab
  obtain ⟨κ,hκ,hk⟩ := sieve_kernel ha' hb.le hB.le 0.34 (by decide : 0 < 1)
  have h₁ := harmonic_upper_mass ha' hab hB.le
  have h₂ := neg_power_eventually (by positivity : 0 < a/3) zero_lt_one
  refine ⟨B*(b-a)+1, B*(b+7), κ, by nlinarith, by positivity, hκ, ?_⟩
  filter_upwards [h,hk,h₁,h₂,eventually_ge_atTop 1] with X h hk h₁ h₂ hx
  obtain ⟨R,c,hc⟩ := h
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  refine ⟨fun n => divisorSum R c n / n,fun n => div_nonneg (hc.nonneg _) (by positivity),
    fun n => div_le_div_of_nonneg_right (hc.upper _) (by positivity),
    (h₁ _ _ _ hc).trans (add_le_add le_rfl h₂),?_⟩
  intro v hv
  have h₃ := hk _ _ le_rfl (rpow_le_rpow_of_exponent_le hx' hab) le_rfl R hc.level c
    hc.bound hc.nonneg hc.mass hc.mean _ (Twist.one 1) v hv
  rw [band_eq_block]
  unfold sieveSum signal at h₃
  refine le_trans (le_of_eq ?_) h₃
  apply congrArg (fun z : ℂ => ‖z‖)
  exact sum_congr rfl (fun n _ => by push_cast; ring)

end Erdos470.Elementary
end
end

/- ## HRank -/
section

open Filter Finset Real
noncomputable section
namespace Erdos470.Elementary

private theorem cube_level {r₀ U r D : ℝ} (h₀ : 0 ≤ r₀) (hU : r₀ ≤ U)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (h : r₀^2 * r ≤ D * (1 + log r)) :
    r₀^3 ≤ (11*D)^(1.25:ℝ) * √U * r^(-1.125:ℝ) := by
  have hr' : 0 < r := by linarith
  have h₁ : 1 + log r ≤ 11 * r^(0.1:ℝ) := by
    linarith [(le_div_iff₀ (by norm_num : (0:ℝ) < 0.1)).mp
      (log_le_rpow_div hr'.le (show (0:ℝ) < 0.1 by norm_num)),
      one_le_rpow hr (show (0:ℝ) ≤ 0.1 by norm_num)]
  have h₂ : r₀^2 ≤ (11*D)*r^(-0.9:ℝ) := by
    rw [show (-0.9:ℝ) = 0.1-1 by norm_num,rpow_sub hr',rpow_one,← mul_div_assoc,
      le_div_iff₀ hr']
    exact h.trans ((mul_le_mul_of_nonneg_left h₁ hD).trans_eq (by ring))
  have h₃ := mul_le_mul (rpow_le_rpow (sq_nonneg _) h₂ (show (0:ℝ) ≤ 1.25 by norm_num))
    (sqrt_le_sqrt hU) (sqrt_nonneg _) (by positivity)
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hr'.le,
    show (-0.9:ℝ) * 1.25 = -1.125 by norm_num] at h₃
  have he : (r₀^2)^(1.25:ℝ)*√r₀ = r₀^3 := by
    rw [← rpow_natCast,← rpow_mul h₀,sqrt_eq_rpow,← rpow_add' h₀ (by norm_num)]
    norm_num
  rw [he] at h₃
  exact h₃.trans_eq (by ring)

variable {ι : Type} {D U : ℝ} {f : ι → ℝ}

private theorem cube_finite (S : Finset ι) (hD : 0 ≤ D)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ U)
    (h : ∀ T ⊆ S, ∀ i ∈ T, (∀ j ∈ T, f i ≤ f j) →
      f i ^ 2 * T.card ≤ D * (1 + log (T.card:ℝ))) :
    (∑ i ∈ S, f i ^ 3) ≤
      ∑ k ∈ Icc 1 S.card, (11*D)^(1.25:ℝ) * √U * (k:ℝ)^(-1.125:ℝ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨i,hi,hi'⟩ := S.exists_min_image f hs
    have h₁ := ih (S.erase i) (erase_ssubset hi)
      (fun j hj => hf _ (mem_of_mem_erase hj))
      (fun T ht => h T (ht.trans (erase_subset _ _)))
    have h₂ := cube_level (hf _ hi).1 (hf _ hi).2
      (show 1 ≤ (S.card:ℝ) by exact_mod_cast card_pos.mpr hs) hD (h S (Subset.refl S) i hi hi')
    rw [← sum_erase_add S _ hi]
    have he := sum_Icc_succ_top (show 1 ≤ (S.erase i).card + 1 by omega)
      (fun k : ℕ => (11*D)^(1.25:ℝ) * √U * (k:ℝ)^(-1.125:ℝ))
    rw [card_erase_add_one hi] at he
    rw [he]
    exact add_le_add h₁ h₂

theorem cube_moment (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ι) (f : ι → ℝ) (U : ℝ),
      (∀ i ∈ S, 0 ≤ f i ∧ f i ≤ U) →
      (∀ T ⊆ S, ∀ i ∈ T, (∀ j ∈ T, f i ≤ f j) →
        f i ^ 2 * T.card ≤ D * (1 + log (T.card:ℝ))) →
      (∑ i ∈ S, f i ^ 3) ≤ C * √U := by
  have hs := Real.summable_nat_rpow.mpr (by norm_num : (-1.125:ℝ) < -1)
  have hp := hs.tsum_pos (fun i => by positivity) 1 (by norm_num)
  let C := (11*D)^(1.25:ℝ) * ∑' k : ℕ, (k:ℝ)^(-1.125:ℝ)
  refine ⟨C, by unfold C; positivity,?_⟩
  intro S f U hf h
  refine (cube_finite S hD.le hf h).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => by positivity))
    (by positivity)).trans_eq (by unfold C; ring)

end Erdos470.Elementary
end
end

/- ## HLarge -/
section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {δ a b D H E θ : ℝ} {X : ℕ} {w : ℕ → ℝ} {ξ : ℕ → ℂ}
variable {S : Finset ℤ}

private theorem large_spacing (hδ : 0 < δ) (hw : 0 < log (X:ℝ)) (θ : ℝ)
    (i j : ℤ) :
    (1+log (X:ℝ) * |gridArg X δ θ i - gridArg X δ θ j|)⁻¹ ≤
      (1+10/δ) * (1+|(j:ℝ)-i|)⁻¹ := by
  rw [gridArg_sub,abs_div,gridScale,abs_of_pos (by positivity : 0 < 10/δ*log (X:ℝ)),abs_sub_comm]
  let t := |(j:ℝ)-i|
  have ht : 0 ≤ t := abs_nonneg _
  have h : 0 < 10/δ := by positivity
  rw [show log (X:ℝ) * (t/(10/δ*log (X:ℝ))) = t/(10/δ) by field_simp,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  change 1+t ≤ _
  have he : t / (10/δ) * (10/δ) = t := div_mul_cancel₀ _ h.ne'
  nlinarith [div_nonneg ht h.le]

private def fourierTest (X : ℕ) (δ θ : ℝ) (i : ℤ) (n : ℕ) :=
  phase (gridArg X δ θ i * log (n:ℝ))

private theorem large_row (hδ : 0 < δ) (hw : 0 < log (X:ℝ)) (hD : 0 < D)
    (hw' : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖∑ n ∈ band X a b, (w n:ℂ) * phase (v * log (n:ℝ))‖ ≤
        D / (1+log (X:ℝ)*|v|) + E)
    (hS : S ⊆ prodGrid X δ) (θ : ℝ) (i : ℤ) (hi : i ∈ S) :
    (∑ j ∈ S, ‖∑ n ∈ band X a b,
      (w n:ℂ) * (fourierTest X δ θ i n * conj (fourierTest X δ θ j n))‖) ≤
      (2*D*(1+10/δ)) * (1+log (S.card:ℝ)) + S.card * E := by
  have hQ : 0 < gridScale X δ := by unfold gridScale; positivity
  have h (j : ℤ) (hj : j ∈ S) :
      ‖∑ n ∈ band X a b, (w n:ℂ) * (fourierTest X δ θ i n * conj (fourierTest X δ θ j n))‖ ≤
      D * (1+10/δ) * (1+|(j:ℝ)-i|)⁻¹ + E := by
    simp only [fourierTest, ← phase_sub, ← sub_mul]
    refine (hw' _ (gridArg_diameter hQ (hS hi) (hS hj))).trans ?_
    rw [div_eq_mul_inv D, mul_assoc D]
    exact add_le_add (mul_le_mul_of_nonneg_left (large_spacing hδ hw θ i j) hD.le) le_rfl
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  exact (mul_le_mul_of_nonneg_left (sum_inv_dist_le (fun j => j) Function.injective_id S i)
    (by positivity)).trans_eq (by ring)

private def roughCoef (X : ℕ) (δ : ℝ) (ξ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (rho ⌊(X:ℝ)^δ⌋₊ n:ℂ) * ξ n / n

private theorem roughCoef_le (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (h : ∀ n, rho ⌊(X:ℝ)^δ⌋₊ n / n ≤ w n) (n : ℕ) :
    ‖roughCoef X δ ξ n‖ ≤ w n := by
  rw [roughCoef,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rho_nonneg _ _),Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (rho_nonneg _ _) (hξ n)) (by positivity)).trans (h n)

private theorem rough_grid_sum (X : ℕ) (δ a b θ : ℝ) (ξ : ℕ → ℂ) (i : ℤ) :
    gridPoly X δ a b ξ θ i =
      ∑ n ∈ band X a b, roughCoef X δ ξ n * fourierTest X δ θ i n := by
  unfold gridPoly harmonic roughCoef fourierTest
  exact sum_congr rfl (fun i _ => by ring)

private theorem large_trivial (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (h : ∀ n, rho ⌊(X:ℝ)^δ⌋₊ n / n ≤ w n)
    (hm : (∑ n ∈ band X a b, w n) ≤ H) (θ : ℝ) (i : ℤ) :
    ‖gridPoly X δ a b ξ θ i‖ ≤ H := by
  rw [rough_grid_sum]
  exact (norm_sum_le_of_le (band X a b) (fun n _ => by
    rw [norm_mul,fourierTest,norm_phase,mul_one]; exact roughCoef_le hξ h n)).trans hm

private theorem large_rank_algebra {r L T : ℝ}
    (hr : 0 < r) (h : L^2*r^2 ≤ H * (r * (T + r*E))) (he : 2*H*E ≤ L^2) :
    L^2*r ≤ 2*H*T := by
  have h₁ : L^2*r ≤ H*(T+r*E) :=
    (mul_le_mul_iff_left₀ hr).mp (by linarith only [h])
  linarith only [h₁,mul_le_mul_of_nonneg_right he hr.le]

private theorem large_rank (hδ : 0 < δ) (hw : 0 < log (X:ℝ)) (hD : 0 < D)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (hn : ∀ n, 0 ≤ w n) (h : ∀ n, rho ⌊(X:ℝ)^δ⌋₊ n / n ≤ w n)
    (hm : (∑ n ∈ band X a b, w n) ≤ H)
    (hw' : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖∑ n ∈ band X a b, (w n:ℂ) * phase (v * log (n:ℝ))‖ ≤
        D / (1+log (X:ℝ)*|v|) + E)
    (hS : S ⊆ prodGrid X δ) (hS' : S.Nonempty)
    {L : ℝ} (hL : 0 ≤ L) (he : 2*H*E ≤ L^2)
    (hf : ∀ i ∈ S, L ≤ ‖gridPoly X δ a b ξ θ i‖) :
    L^2 * S.card ≤ (2*H*(2*D*(1+10/δ))) * (1+log (S.card:ℝ)) := by
  have h₀ := prod_gram_le S (band X a b) (fourierTest X δ θ) (roughCoef X δ ξ) w w L hL
    (fun n _ => hn n) (fun n _ => hn n)
    (fun n _ => by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (roughCoef_le hξ h n) 2)
    (fun i hi => by rw [← rough_grid_sum]; exact hf i hi)
  set A := 2*D*(1+10/δ)
  have hr := sum_le_card_nsmul S (fun i =>
    ∑ j ∈ S, ‖∑ n ∈ band X a b,
      (w n:ℂ) * (fourierTest X δ θ i n * conj (fourierTest X δ θ j n))‖)
    (A * (1+log (S.card:ℝ)) + S.card * E) (large_row hδ hw hD hw' hS θ)
  rw [nsmul_eq_mul] at hr
  have hH := (sum_nonneg (fun n _ => hn n)).trans hm
  have h₁ := h₀.trans (mul_le_mul hm hr
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hH)
  exact (large_rank_algebra (by exact_mod_cast card_pos.mpr hS') h₁ he).trans_eq (by ring)

def HasRoughCancellation (δ a b : ℝ) (ξ : ℕ → ℂ) : Prop :=
  ∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ u : ℝ,
    t ≤ |u| → |u| ≤ (X:ℝ)^2 → ‖harmonic X ⌊(X:ℝ)^δ⌋₊ a b ξ u‖ ≤ ε

private theorem large_cubic (hδ : 0 < δ) (ha : δ ≤ a) (hab : a ≤ b)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) :
    ∃ κ C H : ℝ, 0 < κ ∧ 0 < C ∧ 0 < H ∧
      ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ,
        (∀ i, ‖gridPoly X δ a b ξ θ i‖ ≤ H) ∧
        ∀ S ⊆ prodGrid X δ, (∀ i ∈ S, (X:ℝ)^(-κ) ≤ ‖gridPoly X δ a b ξ θ i‖) →
        ∀ U : ℝ, (∀ i ∈ S, ‖gridPoly X δ a b ξ θ i‖ ≤ U) →
          (∑ i ∈ S, ‖gridPoly X δ a b ξ θ i‖^3) ≤ C * √U := by
  obtain ⟨H,D,κ,hH,hD,hκ,hk⟩ := harmonic_kernel hδ ha hab
  obtain ⟨C,hC,hc⟩ := cube_moment (ι := ℤ)
    (show 0 < 2*H*(2*D*(1+10/δ)) by positivity)
  refine ⟨κ/4,C,H,by positivity,hC,hH,?_⟩
  have hpow := pow_dominates (show -κ < -(κ/4)*(2:ℕ) by push_cast; linarith) (2*H)
  filter_upwards [hk,hpow,eventually_ge_atTop 2] with X hk hpow hX
  obtain ⟨w,hn,h,hm,hw⟩ := hk
  intro θ
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  rw [rpow_mul_natCast (by linarith : 0 ≤ (X:ℝ))] at hpow
  refine ⟨large_trivial hξ h hm θ,?_⟩
  intro S hS hS' U hU
  refine hc S (fun i => ‖gridPoly X δ a b ξ θ i‖) U
    (fun i hi => ⟨norm_nonneg _,hU i hi⟩) ?_
  intro T hT i hi hmin
  exact large_rank hδ (log_pos hx) hD hξ hn h hm hw (hT.trans hS)
    ⟨i,hi⟩ (norm_nonneg _) (hpow.trans
      (pow_le_pow_left₀ (by positivity) (hS' i (hT hi)) 2)) hmin

theorem hasProdLarge_of_cancellation (hδ : 0 < δ) (ha : δ ≤ a) (hab : a ≤ b)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hcan : HasRoughCancellation δ a b ξ) :
    HasProdLarge δ a b ξ := by
  obtain ⟨κ,C,H,hκ,hC,hH,h⟩ := large_cubic hδ ha hab hξ
  refine ⟨κ,C*√H,hκ,by positivity,?_,?_⟩
  · filter_upwards [h] with X hX
    intro θ _
    exact (hX θ).2 _ (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
      H (fun i _ => (hX θ).1 i)
  intro t ε ht he
  let U := (ε/C)^2
  have hU : 0 < U := by unfold U; positivity
  filter_upwards [h,hcan t U ht hU,eventually_ge_atTop 2] with X hX hf hx
  intro θ hθ
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hw := log_pos hx'
  have hq : 0 < gridScale X δ := by unfold gridScale; positivity
  have hg : (X:ℝ)^(0.34:ℝ) ≤ (X:ℝ)^2 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hx'.le (by norm_num)
  have hu (j : ℤ) (hj : j ∈ prodGrid X δ) : |gridArg X δ θ j| ≤ (X:ℝ)^2 := by
    have h₀ := gridArg_abs (θ := θ) hq hj
    have h₁ := abs_add_le (gridArg X δ θ j - θ) θ
    rw [sub_add_cancel] at h₁
    linarith [sq_nonneg (X:ℝ)]
  refine le_trans ((hX θ).2 _ (filter_subset _ _)
    (fun j hj => (mem_filter.mp hj).2.1) U ?_) ?_
  · intro j hj
    obtain ⟨hj,_,htj⟩ := mem_filter.mp hj
    exact hf _ htj (hu _ hj)
  · exact le_of_eq (by unfold U; rw [sqrt_sq (by positivity),mul_div_cancel₀ _ hC.ne'])

end Erdos470.Elementary
end
end

/- ## ProdCancel -/
section

namespace Erdos470.Elementary.Transfer

def PeriodicRoughCancellation : Prop :=
  ∀ {q : ℕ} {δ a b : ℝ} {ξ : ℕ → ℂ}, 0 < q → 0 < δ → δ ≤ a → a < b → b ≤ 0.4 →
    Twist q ξ → HasRoughCancellation δ a b ξ

theorem allProdLarge_of_periodic (h : PeriodicRoughCancellation) : AllProdLarge := by
  intro q δ a b ξ hq hδ ha hab hb hξ
  exact hasProdLarge_of_cancellation hδ ha hab.le hξ.bound (h hq hδ ha hab hb hξ)

theorem smallFactors_of_periodic (h : PeriodicRoughCancellation) :
    SmallComparison ∧ SmallOscillation :=
  ⟨smallComparison (allProdLarge_of_periodic h), smallOscillation (allProdLarge_of_periodic h)⟩

end Erdos470.Elementary.Transfer
end

/- ## ProdPrimeNorm -/
section

open Finset Real Filter
noncomputable section
namespace Erdos470.Elementary.Transfer

variable {X N : ℕ} {B C : ℝ}

private def weightedPrimes (u v : ℕ) :=
  ∑ p ∈ Ioc u v with p.Prime, log (p:ℝ)/p

private def broadCount (X N : ℕ) :=
  log (X:ℝ) * ∑ p ∈ Ioc X N with p.Prime, (1:ℝ)/p

private theorem weightedPrimes_split (h : X ≤ N) :
    (∑ p ∈ Icc 1 X with p.Prime, log (p:ℝ)/p) + weightedPrimes X N =
    ∑ p ∈ Icc 1 N with p.Prime, log (p:ℝ)/p := by
  have hdis : Disjoint ((Icc 1 X).filter Nat.Prime) ((Ioc X N).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Icc.mp (mem_filter.mp h₁).1).2
  have hunion : ((Icc 1 X).filter Nat.Prime ∪ (Ioc X N).filter Nat.Prime) =
      (Icc 1 N).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
    grind
  rw [weightedPrimes, ← sum_union hdis,hunion]

private theorem weightedPrimes_approx
    (hm : ∀ n : ℕ, 1 ≤ n →
      |(∑ p ∈ Icc 1 n with p.Prime, log (p:ℝ)/p) - log (n:ℝ)| ≤ C)
    (hX : 1 ≤ X) (h : X ≤ N) :
    |weightedPrimes X N - (log (N:ℝ) - log (X:ℝ))| ≤ 2*C := by
  have h₁ := abs_le.mp (hm X hX)
  have h₂ := abs_le.mp (hm N (hX.trans h))
  have h₃ := weightedPrimes_split h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem broad_log_width (hX : 1 ≤ X) (h : X ≤ N)
    (hN : N = ⌊exp B * (X:ℝ)⌋₊) :
    B-1 ≤ log (N:ℝ) - log (X:ℝ) ∧ log (N:ℝ) - log (X:ℝ) ≤ B := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hX.trans h
  have hn' : 0 < (N:ℝ) := by linarith
  have heq : log (exp B * (X:ℝ)) = B + log (X:ℝ) := by
    rw [Real.log_mul (exp_pos _).ne' hx.ne', Real.log_exp]
  have h₁ : (N:ℝ) ≤ exp B * X := by rw [hN]; exact Nat.floor_le (by positivity)
  have h₂ : exp B * X < (N:ℝ) + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
  have h₃ := Real.log_le_sub_one_of_pos (div_pos (show 0 < exp B * X by positivity) hn')
  rw [Real.log_div (by positivity) hn'.ne', heq] at h₃
  have h₄ : exp B * X / N ≤ 2 := (div_le_iff₀ hn').mpr (by linarith)
  exact ⟨by linarith,by linarith [Real.log_le_log hn' h₁]⟩

private theorem broadCount_bounds (hX : 1 ≤ X)
    (hN : N = ⌊exp B * (X:ℝ)⌋₊) :
    broadCount X N ≤ weightedPrimes X N ∧
      weightedPrimes X N ≤ (log (X:ℝ)+B) * ∑ p ∈ Ioc X N with p.Prime, (1:ℝ)/p := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hpt (p : ℕ) (hp : p ∈ (Ioc X N).filter Nat.Prime) :
      log (X:ℝ) ≤ log (p:ℝ) ∧ log (p:ℝ) ≤ log (X:ℝ)+B := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have h₃ : (p:ℝ) ≤ exp B * X := (Nat.cast_le.mpr h₂).trans
      (by rw [hN]; exact Nat.floor_le (by positivity))
    have hp' : 0 < (p:ℝ) := hx.trans_le (Nat.cast_le.mpr h₁.le)
    have h₄ := Real.log_le_log hp' h₃
    rw [Real.log_mul (exp_pos _).ne' hx.ne', Real.log_exp, add_comm] at h₄
    exact ⟨Real.log_le_log hx (Nat.cast_le.mpr h₁.le), h₄⟩
  unfold weightedPrimes broadCount
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply sum_le_sum
    intro p hp
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hpt p hp).1 (by positivity)
  · apply sum_le_sum
    intro p hp
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hpt p hp).2 (by positivity)

private theorem broadCount_close (hC : 1 ≤ C)
    (hm : ∀ n : ℕ, 1 ≤ n →
      |(∑ p ∈ Icc 1 n with p.Prime, log (p:ℝ)/p) - log (n:ℝ)| ≤ C)
    (hX : 1 ≤ X) (hB : 1 ≤ B) (hw : B * (B+2*C) ≤ log (X:ℝ))
    (hN : N = ⌊exp B * (X:ℝ)⌋₊) : |broadCount X N - B| ≤ 2*C+2 := by
  have hB₀ : 0 < B := by linarith
  have h : X ≤ N := by
    rw [hN]
    exact Nat.le_floor (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr hB₀.le))
  have h₁ := abs_le.mp (weightedPrimes_approx hm hX h)
  have h₂ := broad_log_width hX h hN
  obtain ⟨h₃,h₄⟩ := broadCount_bounds hX hN
  have hp : broadCount X N ≤ B+2*C := by linarith
  have hw₀ : 0 < log (X:ℝ) := by nlinarith
  have h₅ : B * (∑ p ∈ Ioc X N with p.Prime, (1:ℝ)/p) ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_left hw₀).mp
    rw [mul_one,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hp hB₀.le).trans hw
  rw [add_mul] at h₄
  unfold broadCount at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem against_broad (hX : exp B ≤ (X:ℝ)) :
    against X (broad X B) = (broadCount X ⌊exp B * (X:ℝ)⌋₊ : ℂ) := by
  let N := ⌊exp B * (X:ℝ)⌋₊
  have hn : N ≤ X^2 := by
    have h : (N:ℝ) ≤ (X:ℝ)^2 := (Nat.floor_le (by positivity)).trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hX (by positivity))
    exact_mod_cast h
  have hset : ((sample X).filter Nat.Prime).filter (fun n => n ∈ Ioc X N) =
      (Ioc X N).filter Nat.Prime := by
    ext n
    simp only [sample,mem_filter,mem_Ioc]
    grind
  rw [against, broadCount, Complex.ofReal_mul, Complex.ofReal_sum]
  unfold broad
  rw [← sum_filter, hset]
  congr 1
  exact sum_congr rfl fun _ _ => by push_cast; rfl

theorem broad_prime_error :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ᶠ X : ℕ in atTop,
      ‖against X (broad X B) - (B:ℂ)‖ ≤ C := by
  obtain ⟨C,hC,hm⟩ := mertens
  refine ⟨2*C+2, by linarith, ?_⟩
  intro B hB
  filter_upwards [eventually_ge_atTop 1,
    prod_nat_log_atTop.eventually (eventually_ge_atTop (B*(B+2*C))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp B))] with X hX hw hx
  rw [against_broad hx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact broadCount_close hC hm hX hB hw rfl

end Erdos470.Elementary.Transfer
end
end

/- ## ProdNeutral -/
section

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

theorem short_total_zero (h : ShortWindow X H u v e) :
    total X (short X H u v 0 0) = ((((v:ℝ)-u)/H:ℝ):ℂ) := by
  have hs := sum_short_support h 0 0 (fun _ => 1)
  simp only [one_mul,shortPhase,zero_mul,zero_div,add_zero,phase_zero,
    sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub h.order] at hs
  rw [total,hs]
  push_cast
  ring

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

private theorem against_comparison (X H u v : ℕ) (B : ℝ) :
    against X (compareTest X H u v B) =
      against X (short X H u v 0 0) -
      ((((v:ℝ)-u)/(H*B):ℝ):ℂ) * against X (broad X B) := by
  simp only [against,compareTest,sum_sub_distrib,← Finset.mul_sum]
  ring

private theorem norm_untwisted (h : ShortWindow X H u v e) (hB : 1 ≤ B)
    (h₁ : ‖against X (broad X B) - (B:ℂ)‖ ≤ C)
    (h₂ : ‖against X (compareTest X H u v B)‖ ≤ ε/2)
    (h₃ : 8 / B * C ≤ ε/2) :
    ‖against X (short X H u v 0 0) - total X (short X H u v 0 0)‖ ≤ ε := by
  have hB' : 0 < B := by linarith
  have hh := h.hpos
  let w := ((v:ℝ)-u)/(H*B)
  have hw : ‖(w:ℂ)‖ ≤ 8/B := by
    have hv : (u:ℝ) ≤ v := by exact_mod_cast h.order
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ w by
      unfold w; exact div_nonneg (sub_nonneg.mpr hv) (by positivity))]
    unfold w
    rw [div_le_div_iff₀ (by positivity) hB']
    exact (mul_le_mul_of_nonneg_right h.width hB'.le).trans_eq (by ring)
  have hw' : (w:ℂ) * (B:ℂ) = ((((v:ℝ)-u)/H:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    unfold w
    field_simp
  have hid : against X (short X H u v 0 0) - total X (short X H u v 0 0) =
      against X (compareTest X H u v B) + (w:ℂ) * (against X (broad X B) - (B:ℂ)) := by
    rw [short_total_zero h,against_comparison,mul_sub (w:ℂ),hw']
    unfold w
    ring
  rw [hid]
  apply (norm_add_le _ _).trans
  apply le_trans _ (add_halves ε).le
  apply add_le_add h₂
  rw [norm_mul]
  exact (mul_le_mul hw h₁ (norm_nonneg _) (by positivity)).trans h₃

theorem test_neutral (hcomp : TestComparison) (he : 0 < e) (he' : e ≤ 0.001)
    (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, LocalRange X H u v e →
      ‖against X (short X H u v 0 0) - total X (short X H u v 0 0)‖ ≤ ε := by
  obtain ⟨C,hC,hb⟩ := broad_prime_error
  let B := 1+16*C/ε
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB' : 0 < B := by linarith
  have h₃ : 8 / B * C ≤ ε/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB']
    unfold B
    field_simp
    linarith
  filter_upwards [eventually_shortWindow he he',hb B hB,hcomp he he' hB (half_pos hε)]
    with X hw h₁ h₂
  intro H u v hl
  exact norm_untwisted (hw H u v hl) hB h₁ (h₂ H u v hl) h₃

end Erdos470.Elementary.Transfer
end
end

/- ## ProdNorm -/
section

open Finset Real Filter PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer

variable {X H u v : ℕ} {e A ε β : ℝ}

private theorem local_prefix (h : LocalRange X H u v e) {w : ℕ} (hw : w ∈ Icc u v) :
    LocalRange X H u w e :=
  ⟨h.lower,h.upper,h.left,(mem_Icc.mp hw).1,(mem_Icc.mp hw).2.trans h.right⟩

private theorem local_Ico (u v : ℕ) : Ico (u+1) (v+1) = Ioc u v := by
  ext n
  rw [mem_Ico,mem_Ioc]
  omega

private theorem linear_abel (h : ShortWindow X H u v e) (hε : 0 ≤ ε)
    (hprefix : ∀ w ∈ Icc u v, ‖∑ n ∈ Ioc u w, primeDiff X H n‖ ≤ ε)
    (hβ : |β| * H ≤ A) :
    ‖∑ n ∈ Ioc u v, primeDiff X H n * shortPhase X 0 β n‖ ≤ ε * (1 + 64*A) := by
  let T (n : ℕ) := 1 + 8*|β| * ((v:ℝ)+1 - n)
  have h₁ (j : ℕ) (hj : j ∈ Icc (u+1) (v+1)) :
      ‖∑ n ∈ Ico (u+1) j, primeDiff X H n‖ ≤ ε := by
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [local_Ico]
    exact hprefix w (mem_Icc.mpr ⟨by omega,by omega⟩)
  have h₂ : ‖shortPhase X 0 β (v+1)‖ ≤ T (v+1) := by
    simp [T,shortPhase]
  have h₃ (i : ℕ) (_ : i ∈ Ico (u+1) (v+1)) :
      ‖shortPhase X 0 β i - shortPhase X 0 β (i+1)‖ ≤ T i - T (i+1) := by
    simp only [shortPhase, zero_mul, zero_div, zero_add]
    apply (phase_lip _ _).trans_eq
    rw [show β * ((i:ℝ)-X) - β * (↑(i+1:ℕ)-X) = -β by push_cast; ring, abs_neg]
    unfold T
    push_cast
    ring
  have h₄ : T (u+1) ≤ 1 + 64*A := by
    unfold T
    push_cast
    linarith [mul_le_mul_of_nonneg_left h.width (abs_nonneg β)]
  rw [← local_Ico]
  exact (abel_bound (primeDiff X H) (shortPhase X 0 β) T (Nat.succ_le_succ h.order)
    hε h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_left h₄ hε)

theorem test_linear (hcomp : TestComparison) (he : 0 < e) (he' : e ≤ 0.001)
    (hA : 1 ≤ A) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, ∀ β : ℝ, LocalRange X H u v e → |β| * H ≤ A →
      ‖against X (short X H u v 0 β) - total X (short X H u v 0 β)‖ ≤ ε := by
  have hA' : 0 < 1 + 64*A := by linarith
  have heps := div_pos hε hA'
  filter_upwards [eventually_shortWindow he he',test_neutral hcomp he he' heps] with X hw hn
  intro H u v β h hβ
  have h₀ := hw H u v h
  have hpre (w : ℕ) (hw' : w ∈ Icc u v) : ‖∑ n ∈ Ioc u w, primeDiff X H n‖ ≤ ε/(1+64*A) := by
    have hr := local_prefix h hw'
    have h₁ := hn H u w hr
    rw [short_discrepancy (hw H u w hr)] at h₁
    simpa [shortPhase] using h₁
  rw [short_discrepancy h₀]
  exact (linear_abel h₀ heps.le hpre hβ).trans_eq (div_mul_cancel₀ _ hA'.ne')

theorem testPrimes (hcomp : TestComparison) (hosc : TestOscillation) : TestPrimes := by
  intro e T ε he he' hT hε p q hq
  obtain ⟨A,hA,hh⟩ := hosc he he' hT hε p q hq
  filter_upwards [hh,test_linear hcomp he he' hA hε] with X h₁ h₂
  intro H u v β hl hβ
  by_cases h : p ≠ 0 ∨ A ≤ |β| * H
  · exact h₁ H u v β hl hβ h
  have hp : p = 0 := by_contra fun hp => h (Or.inl hp)
  have hb : |β| * H ≤ A := (not_le.mp (fun hh => h (Or.inr hh))).le
  subst p
  simpa only [Int.cast_zero, zero_div] using h₂ H u v β hl hb

end Erdos470.Elementary.Transfer
end
end

/- ## SmoothLink -/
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

variable {A B U : ℕ}

theorem tests_of_periodic (h : PeriodicRoughCancellation) : TestPrimes :=
  testPrimes (comparison_of_small (smallFactors_of_periodic h).1)
    (oscillation_of_small (smallFactors_of_periodic h).2)

end Transfer
end Erdos470.Elementary
end
end

open Filter Finset Real Erdos470.Elementary.Transfer

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3_H2_R2_H1_R1.H2]
  intro h e T ε he he' hT hε p q hq
  have hr : PeriodicRoughCancellation := by
    intro r δ a b ξ hq hd ha hab hb hξ
    exact h r δ a b ξ hq hd ha hab hb hξ.bound hξ.congr
  filter_upwards [tests_of_periodic hr he he' hT hε p q hq] with X hX
  intro H u v β h₁ h₂ h₃ h₄ h₅ hβ
  exact hX H u v β ⟨h₁,h₂,h₃,h₄,h₅⟩ hβ
