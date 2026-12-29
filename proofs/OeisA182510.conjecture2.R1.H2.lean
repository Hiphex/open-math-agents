import FormalConjectures.OEIS.«182510»
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
import OMAReductions.R_OeisA182510_conjecture2_R1

/-! A bit-sliced, kernel-checked certificate for the finite counterexample.
The signed recurrence is evaluated with verified binary borrow propagation;
267 chunks independently certify boundary values and sign counts. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace DottyXor
def cmask (n : ℕ) : ℕ := (1 <<< n) - 1
def ctrunc (n x : ℕ) : ℕ := x &&& cmask n
def repeatC (n pattern width : ℕ) : ℕ → ℕ
  | 0 => ctrunc n pattern
  | k+1 =>
    let x := repeatC n pattern width k
    if n ≤ (width <<< k) then x else ctrunc n (x ||| (x <<< (width <<< k)))
def onesFirst (n w k : ℕ) : ℕ := repeatC n (cmask (min n w)) (2*w) k
def zerosFirst (n w k : ℕ) : ℕ :=
  if n ≤ w then 0 else (onesFirst (n-w) w k) <<< w
def nCol (n s j k : ℕ) : ℕ :=
  let w := 1 <<< j
  let t := s % (2*w)
  if t < w then
    let d := w-t
    if n ≤ d then 0 else onesFirst (n-d) w k <<< d
  else
    let d := 2*w-t
    if n ≤ d then cmask n else cmask d ||| (zerosFirst (n-d) w k <<< d)
def pref (n w : ℕ) : ℕ → ℕ
  | 0 => ctrunc n w
  | k+1 => let x := pref n w k
           if n ≤ (3 <<< k) then x else ctrunc n (x ^^^ (x <<< (3 <<< k)))
def seed (x y : Bool) : ℕ :=
    (if x then 1 else 0) ^^^ (if y then 2 else 0) ^^^ (if Bool.xor x y then 4 else 0)
def bCol (n s k j C : ℕ) (u v : ℤ) : ℕ :=
  let F := (C ^^^ nCol n s j k) &&& (cmask n ^^^ 3)
  pref n (F ^^^ (F <<< 1) ^^^ seed (u.testBit j) (v.testBit j)) k
def bNext (n s k j C B : ℕ) : ℕ :=
  let X := (B <<< 1) ^^^ nCol n s j k
  let Y := B <<< 2
  (((cmask n ^^^ X) &&& (Y ||| C)) ||| (Y &&& C)) &&& (cmask n ^^^ 3)
structure ColState where
  borrow : ℕ
  nz : ℕ
  neg : ℕ
  e0 : ℕ
  e1 : ℕ
  deriving Repr
def colIter (n s k : ℕ) (u v : ℤ) : ℕ → ColState
  | 0 =>
    let b := bCol n s k 0 0 u v
    ⟨bNext n s k 0 0 b, b, b, if b.testBit (n-2) then 1 else 0, if b.testBit (n-1) then 1 else 0⟩
  | j+1 =>
    let z := colIter n s k u v j
    let b := bCol n s k (j+1) z.borrow u v
    let w := 1 <<< (j+1)
    ⟨bNext n s k (j+1) z.borrow b, z.nz ||| b, b,
      z.e0 + (if b.testBit (n-2) then w else 0),
      z.e1 + (if b.testBit (n-1) then w else 0)⟩
def pcStep (n x j k : ℕ) : ℕ :=
  let w := 1 <<< j
  let m := onesFirst n w k
  (x &&& m) + ((x >>> w) &&& m)
def pc (n k x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => pcStep n (pc n k x j) j k
def signed (j x : ℕ) : ℤ := if x.testBit j then (x:ℤ) - (2:ℤ)^(j+1) else x
def cstats (n s k j : ℕ) (u v : ℤ) : ℤ × ℤ × ℕ × ℕ :=
  let z := colIter (n+2) s k u v j
  (signed j z.e0, signed j z.e1,
    pc n k (ctrunc n z.nz) k, pc n k (ctrunc n z.neg) k)
end DottyXor
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace DottyXor
def dig (b : Bool) : ℤ := if b then 1 else 0
def bor (x y c : Bool) : Bool := (!x && (y || c)) || (y && c)
def hi : ℤ → ℕ → ℤ
  | x, 0 => x
  | x, j+1 => Int.div2 (hi x j)
def borrow (x y : ℤ) : ℕ → Bool
  | 0 => false
  | j+1 => bor (Int.testBit x j) (Int.testBit y j) (borrow x y j)
theorem hi_succ (x : ℤ) (j : ℕ) : hi x (j+1) = hi (Int.div2 x) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg Int.div2 ih
theorem bit_hi (x : ℤ) (j : ℕ) : Int.bodd (hi x j) = Int.testBit x j := by
  induction j generalizing x with
  | zero =>
    change Int.bodd x = Int.testBit x 0
    conv_rhs => rw [← Int.bit_decomp x, Int.testBit_bit_zero]
  | succ j ih =>
    rw [hi_succ, ih]
    conv_rhs => rw [← Int.bit_decomp x, Int.testBit_bit_succ]
theorem div2_sub_borrow (x y : ℤ) (c : Bool) :
    Int.div2 (x-y-dig c) =
      Int.div2 x - Int.div2 y - dig (bor (Int.bodd x) (Int.bodd y) c) := by
  have hx := Int.bodd_add_div2 x
  have hy := Int.bodd_add_div2 y
  rw [Int.div2_val] at hx hy ⊢
  cases h₁ : Int.bodd x <;> cases h₂ : Int.bodd y <;> cases c <;>
    simp [h₁,h₂,dig,bor,Int.div2_val] at hx hy ⊢ <;> omega
theorem hi_sub (x y : ℤ) (j : ℕ) :
    hi (x-y) j = hi x j - hi y j - dig (borrow x y j) := by
  induction j with
  | zero => simp [hi,borrow,dig]
  | succ j ih =>
    simp only [hi,borrow,ih]
    rw [div2_sub_borrow,bit_hi,bit_hi]
theorem bit_sub (x y : ℤ) (j : ℕ) :
    Int.testBit (x-y) j = Bool.xor (Bool.xor (Int.testBit x j) (Int.testBit y j)) (borrow x y j) := by
  rw [← bit_hi,hi_sub]
  simp only [sub_eq_add_neg,Int.bodd_add,Int.bodd_neg,bit_hi]
  cases borrow x y j <;> simp [dig]
end DottyXor
namespace DottyXor
def mk (n : ℕ) : ℕ := 2^n-1
def trunc (n x : ℕ) : ℕ := x &&& mk n
@[simp] theorem test_trunc (n x j : ℕ) :
    (trunc n x).testBit j = (x.testBit j && decide (j< n)) := by simp [trunc,mk,Bool.and_comm]
@[simp] theorem trunc_twice (n x : ℕ) : trunc n (trunc n x) = trunc n x := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [Bool.and_assoc]
theorem trunc_xor (n x y : ℕ) : trunc n (x ^^^ y) = trunc n x ^^^ trunc n y := by
  simp [trunc, Nat.and_xor_distrib_right]
theorem trunc_shift (n x k : ℕ) : trunc n (trunc n x <<< k) = trunc n (x <<< k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [test_trunc, Nat.testBit_shiftLeft]
  by_cases h : j < n
  · have h' : j-k < n := by omega
    simp [h,h']
  · simp [h]
def px (w : ℕ) : ℕ → ℕ
  | 0 => w
  | k+1 => let x := px w k; x ^^^ (x <<< (3 * 2^k))
def pm (n w : ℕ) : ℕ → ℕ
  | 0 => trunc n w
  | k+1 => let x := pm n w k; trunc n (x ^^^ (x <<< (3 * 2^k)))
theorem pm_eq (n w k : ℕ) : pm n w k = trunc n (px w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pm,px,ih,trunc_xor,trunc_shift,trunc_twice]
theorem sl_comm (x a b : ℕ) : (x <<< a) <<< b = (x <<< b) <<< a := by
  simp [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
theorem xor_four (a b c d : ℕ) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by ac_rfl
theorem prefix_tel (w k : ℕ) : px w k ^^^ (px w k <<< 3) = w ^^^ (w <<< (3 * 2^k)) := by
  induction k with
  | zero => simp [px]
  | succ k ih =>
    let x := px w k
    let d := 3 * 2^k
    change (x ^^^ (x <<< d)) ^^^ ((x ^^^ (x <<< d)) <<< 3) = w ^^^ (w <<< (3 * 2^(k+1)))
    rw [Nat.shiftLeft_xor_distrib, xor_four, sl_comm x d 3, ← Nat.shiftLeft_xor_distrib]
    change (px w k ^^^ (px w k <<< 3)) ^^^ ((px w k ^^^ (px w k <<< 3)) <<< d) = _
    rw [ih, Nat.shiftLeft_xor_distrib]
    change (w ^^^ (w <<< d)) ^^^ ((w <<< d) ^^^ ((w <<< d) <<< d)) = _
    have e : (w <<< d) <<< d = w <<< (3 * 2^(k+1)) := by
      simp [Nat.shiftLeft_eq, Nat.pow_add, d, pow_succ]; ring
    rw [e, Nat.xor_assoc, ← Nat.xor_assoc (w <<< d), Nat.xor_self, Nat.zero_xor]
end DottyXor
namespace DottyXor
@[simp] theorem cmask_eq (n : ℕ) : cmask n = mk n := by simp [cmask,mk,Nat.shiftLeft_eq]
@[simp] theorem ctrunc_eq (n x : ℕ) : ctrunc n x = trunc n x := by simp [ctrunc,trunc]
theorem test_repeat (n pattern width k i : ℕ) (hw : 0< width)
    (hp : pattern < 2^width) (hi : i< n) :
    (repeatC n pattern width k).testBit i =
      (if i< width*2^k then pattern.testBit (i%width) else false) := by
  induction k generalizing i with
  | zero =>
    simp only [repeatC,ctrunc_eq,test_trunc,hi,decide_true,Bool.and_true,pow_zero,mul_one]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide : 0< 2) (Nat.le_of_not_gt h)))
  | succ k ih =>
    let d := width*2^k
    have hd : 0< d := by dsimp [d]; positivity
    have hshift : width <<< k = d := by simp [d,Nat.shiftLeft_eq]
    have he : width*2^(k+1) = d+d := by rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    simp only [repeatC,hshift,he]
    by_cases hc : n≤ d
    · rw [if_pos hc,ih i hi]
      have h : i< d := lt_of_lt_of_le hi hc
      change (if i< d then _ else false) = (if i< d+d then _ else false)
      simp [h,show i< d+d by omega]
    · rw [if_neg hc]
      simp only [ctrunc_eq,test_trunc,hi,decide_true,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases h : i< d
      · rw [ih i hi]
        simp only [show ¬ d ≤ i by omega,decide_false,Bool.false_and,Bool.or_false]
        change (if i< d then _ else false) = _
        simp [h,show i< d+d by omega]
      · have hh : d ≤ i := Nat.le_of_not_gt h
        have hsub : i-d< n := by omega
        have hmod : (i-d)%width = i%width := by
          have e : i-d+d=i := by omega
          conv_rhs => rw [← e]
          simp [d,Nat.add_mod]
        rw [ih (i-d) hsub,ih i hi]
        simp only [hh,decide_true,Bool.true_and]
        change ((if i< d then _ else false) || (if i-d< d then _ else false)) = _
        simp only [if_neg h,Bool.false_or,hmod]
        have hh2 : (i-d< d) ↔ i< d+d := by omega
        simp [hh2]
end DottyXor
namespace DottyXor
theorem test_ones (n w k i : ℕ) (hw : 0 < w) (hi : i < n)
    (hk : n ≤ 2*w*2^k) :
    (onesFirst n w k).testBit i = decide (i % (2*w) < w) := by
  unfold onesFirst
  rw [test_repeat n (cmask (min n w)) (2*w) k i (by omega)]
  · rw [if_pos (lt_of_lt_of_le hi hk), cmask_eq, mk, Nat.testBit_two_pow_sub_one]
    have hm := Nat.mod_le i (2*w)
    have he : i%(2*w)< min n w ↔ i%(2*w)< w := by omega
    simp [he]
  · rw [cmask_eq, mk]
    have h : min n w ≤ 2*w := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0< 2) h
    have hpos := Nat.two_pow_pos (min n w)
    omega
  · exact hi

theorem mod_add_half (x w : ℕ) (hw : 0 < w) :
    (x+w)%(2*w) = if x%(2*w)< w then x%(2*w)+w else x%(2*w)-w := by
  let t := x%(2*w)
  have ht : t< 2*w := Nat.mod_lt _ (by omega)
  have he : (x+w)%(2*w) = (t+w)%(2*w) := by simp [t,Nat.mod_add_mod]
  rw [he]
  change (t+w)%(2*w) = if t< w then t+w else t-w
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (show 2*w ≤ t+w by omega)]
    have h' : t+w-2*w = t-w := by omega
    rw [h',Nat.mod_eq_of_lt (show t-w < 2*w by omega)]

theorem bit_half (x w : ℕ) (hw : 0 < w) :
    w ≤ (x+w)%(2*w) ↔ x%(2*w)< w := by
  rw [mod_add_half x w hw]
  have ht := Nat.mod_lt x (show 0< 2*w by omega)
  split_ifs <;> omega

theorem test_zeros (n w k i : ℕ) (hw : 0 < w) (hi : i < n)
    (hk : n ≤ 2*w*2^k) :
    (zerosFirst n w k).testBit i = decide (w ≤ i % (2*w)) := by
  unfold zerosFirst
  split_ifs with h
  · have h' : i< w := by omega
    have hm : i%(2*w)=i := Nat.mod_eq_of_lt (by omega)
    simp [hm,show ¬ w ≤ i by omega]
  · rw [Nat.testBit_shiftLeft]
    by_cases hh : w ≤ i
    · rw [test_ones (n-w) w k (i-w) hw (by omega) (by omega)]
      simp only [hh,decide_true,Bool.true_and]
      have e : i-w+w=i := by omega
      have he := bit_half (i-w) w hw
      rw [e] at he
      simp [he]
    · have hm : i%(2*w)=i := Nat.mod_eq_of_lt (by omega)
      simp [hh,hm]

theorem bit_mod_half (x w : ℕ) (hw : 0 < w) :
    x/w%2=1 ↔ w ≤ x%(2*w) := by
  rw [← Nat.mod_mul_left_div_self x w 2]
  have ht := Nat.mod_lt x (show 0< 2*w by omega)
  constructor
  · intro h
    have h' : 1 ≤ x%(2*w)/w := by omega
    exact (Nat.le_div_iff_mul_le hw).mp h' |> fun h => by simpa using h
  · intro h
    have h' : 1 ≤ x%(2*w)/w := (Nat.le_div_iff_mul_le hw).mpr (by simpa)
    have h'' : x%(2*w)/w < 2 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
    omega

theorem test_ncol (n s j k i : ℕ) (hi : i< n) (hk : n≤ 2^k) :
    (nCol n s j k).testBit i = (s+i).testBit j := by
  unfold nCol
  let w := 2^j
  let t := s%(2*w)
  have hw : 0< w := by dsimp [w]; positivity
  have ht : t< 2*w := Nat.mod_lt _ (by omega)
  have hh : n≤ 2*w*2^k := by
    calc n ≤ 2^k := hk
         _ ≤ 2*w*2^k := Nat.le_mul_of_pos_left _ (by omega)
  rw [show 1 <<< j = w by simp [w,Nat.shiftLeft_eq]]
  rw [Nat.testBit_eq_decide_div_mod_eq (x := s+i), show 2^j=w by rfl]
  have eq : decide ((s+i)/w%2=1) = decide (w≤(s+i)%(2*w)) := by simp [bit_mod_half (s+i) w hw]
  rw [eq]
  have em : (s+i)%(2*w)=(t+i)%(2*w) := by simp [t,Nat.mod_add_mod]
  rw [em]
  by_cases h : t< w
  · rw [if_pos h]
    let d := w-t
    have hd : t+d=w := by dsimp [d]; omega
    change (if n≤ d then 0 else onesFirst (n-d) w k <<< d).testBit i = _
    split_ifs with hn
    · have e : (t+i)%(2*w)=t+i := Nat.mod_eq_of_lt (by omega)
      simp [e,show ¬ w ≤ t+i by omega]
    · rw [Nat.testBit_shiftLeft]
      by_cases he : d ≤ i
      · rw [test_ones (n-d) w k (i-d) hw (by omega) (by omega)]
        simp only [he,decide_true,Bool.true_and]
        have e : t+i=(i-d)+w := by omega
        rw [e]
        simp [bit_half (i-d) w hw]
      · have e : (t+i)%(2*w)=t+i := Nat.mod_eq_of_lt (by omega)
        simp [he,e,show ¬ w ≤ t+i by omega]
  · rw [if_neg h]
    let d := 2*w-t
    have hd : t+d=2*w := by dsimp [d]; omega
    change (if n≤ d then cmask n else cmask d ||| (zerosFirst (n-d) w k <<< d)).testBit i = _
    split_ifs with hn
    · have e : (t+i)%(2*w)=t+i := Nat.mod_eq_of_lt (by omega)
      simp [cmask_eq,mk,hi,e,show w ≤ t+i by omega]
    · simp only [Nat.testBit_or,Nat.testBit_shiftLeft,cmask_eq,mk,Nat.testBit_two_pow_sub_one]
      by_cases he : d ≤ i
      · rw [test_zeros (n-d) w k (i-d) hw (by omega) (by omega)]
        have e : t+i=(i-d)+2*w := by omega
        simp [he,show ¬ i < d by omega,e,Nat.add_mod]
      · have e : (t+i)%(2*w)=t+i := Nat.mod_eq_of_lt (by omega)
        simp [he,show i < d by omega,e,show w ≤ t+i by omega]
end DottyXor
namespace DottyXor
theorem pref_eq (n w k : ℕ) : pref n w k = trunc n (px w k) := by
  induction k with
  | zero => simp [pref,px]
  | succ k ih =>
    simp only [pref,ih,px,ctrunc_eq]
    rw [show 3 <<< k = 3*2^k by simp [Nat.shiftLeft_eq]]
    split_ifs with h
    · apply Nat.eq_of_testBit_eq
      intro i
      simp only [test_trunc,Nat.testBit_xor,Nat.testBit_shiftLeft]
      by_cases hi : i< n
      · have h' : ¬ 3*2^k ≤ i := by omega
        simp [hi,h']
      · simp [hi]
    · simp only [trunc_xor,trunc_twice,trunc_shift]

theorem pref_bit (n w k i : ℕ) (hi : i< n) (hk : n ≤ 2^k) :
    Bool.xor ((pref n w k).testBit i)
      (decide (3 ≤ i) && (pref n w k).testBit (i-3)) = w.testBit i := by
  rw [pref_eq]
  have h := congrArg (fun z : ℕ => z.testBit i) (prefix_tel w k)
  simp only [Nat.testBit_xor,Nat.testBit_shiftLeft] at h
  have hlarge : ¬ 3*2^k ≤ i := by omega
  have hsmall : i-3< n := by omega
  simp [hlarge] at h
  simp [hi,hsmall,h]

def actualBorrow (a : ℕ → ℤ) (s j i : ℕ) : Bool :=
  if i< 2 then false else borrow (Int.xor (a (i-1)) (↑(s+i))) (a (i-2)) j

theorem abit_rec (a : ℕ → ℤ) (s : ℕ)
    (ha : ∀ i, 2 ≤ i → a i = Int.xor (a (i-1)) (↑(s+i)) - a (i-2))
    (j i : ℕ) (hi : 2 ≤ i) :
    (a i).testBit j = Bool.xor (Bool.xor
      (Bool.xor ((a (i-1)).testBit j) ((s+i).testBit j))
      ((a (i-2)).testBit j)) (actualBorrow a s j i) := by
  rw [ha i hi,bit_sub,Int.testBit_lxor]
  simp [actualBorrow,show ¬ i < 2 by omega]
  rfl

theorem actualBorrow_succ (a : ℕ → ℤ) (s j i : ℕ) (hi : 2 ≤ i) :
    actualBorrow a s (j+1) i = bor (Bool.xor ((a (i-1)).testBit j) ((s+i).testBit j))
      ((a (i-2)).testBit j) (actualBorrow a s j i) := by
  simp only [actualBorrow,show ¬ i < 2 by omega,if_false,borrow,Int.testBit_lxor]
  rfl

theorem bNext_sound (n s k j C B : ℕ) (a : ℕ → ℤ) (hk : n ≤ 2^k)
    (hc : ∀ i< n, C.testBit i = actualBorrow a s j i)
    (hb : ∀ i< n, B.testBit i = (a i).testBit j) :
    ∀ i< n, (bNext n s k j C B).testBit i = actualBorrow a s (j+1) i := by
  intro i hin
  unfold bNext
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftLeft,
    cmask_eq,mk,Nat.testBit_two_pow_sub_one,hin,decide_true]
  rw [test_ncol n s j k i hin hk,hc i hin]
  by_cases h : 2 ≤ i
  · rw [actualBorrow_succ a s j i h]
    have h1 : i-1< n := by omega
    have h2 : i-2< n := by omega
    rw [hb (i-1) h1,hb (i-2) h2]
    have hf : (3:ℕ).testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 3< 2^2) (Nat.pow_le_pow_right (by decide) h))
    simp [hf,show 1 ≤ i by omega,h,bor]
  · have ht : (3:ℕ).testBit i = true := by interval_cases i <;> decide
    simp [ht,actualBorrow,show i< 2 by omega]

theorem seed_bit (u v : Bool) (i : ℕ) :
    (seed u v).testBit i = if i=0 then u else if i=1 then v else if i=2 then Bool.xor u v else false := by
  by_cases h : i < 3
  · interval_cases i <;> cases u <;> cases v <;> decide
  · have hi : 3 ≤ i := by omega
    simp only [show i≠ 0 by omega,show i≠ 1 by omega,show i≠ 2 by omega,if_false]
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le (by cases u <;> cases v <;> decide) (Nat.pow_le_pow_right (by decide : 0< 2) hi)
def force (a : ℕ → ℤ) (s j i : ℕ) : Bool :=
  if i< 2 then false else Bool.xor (actualBorrow a s j i) ((s+i).testBit j)
theorem force_rec (a : ℕ → ℤ) (s : ℕ)
    (ha : ∀ i, 2 ≤ i → a i = Int.xor (a (i-1)) (↑(s+i)) - a (i-2))
    (j i : ℕ) (hi : 2 ≤ i) :
    (a i).testBit j = Bool.xor (Bool.xor ((a (i-1)).testBit j) ((a (i-2)).testBit j)) (force a s j i) := by
  rw [abit_rec a s ha j i hi]
  simp only [force,show ¬ i< 2 by omega,if_false]
  generalize (a (i-1)).testBit j = q
  generalize (a (i-2)).testBit j = r
  generalize (s+i).testBit j = t
  generalize actualBorrow a s j i = z
  cases q <;> cases r <;> cases t <;> cases z <;> decide
theorem force_rec3 (a : ℕ → ℤ) (s : ℕ)
    (ha : ∀ i, 2 ≤ i → a i = Int.xor (a (i-1)) (↑(s+i)) - a (i-2))
    (j i : ℕ) (hi : 3 ≤ i) :
    Bool.xor ((a i).testBit j) ((a (i-3)).testBit j) = Bool.xor (force a s j i) (force a s j (i-1)) := by
  rw [force_rec a s ha j i (by omega),force_rec a s ha j (i-1) (by omega)]
  simp only [show i-1-1=i-2 by omega,show i-1-2=i-3 by omega]
  generalize (a (i-2)).testBit j = x
  generalize (a (i-3)).testBit j = y
  generalize force a s j i = z
  generalize force a s j (i-1) = w
  cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem force_col (n s k j C : ℕ) (a : ℕ → ℤ) (hk : n ≤ 2^k)
    (hc : ∀ i< n, C.testBit i = actualBorrow a s j i) (i : ℕ) (hi : i< n) :
    ((C ^^^ nCol n s j k) &&& (cmask n ^^^ 3)).testBit i = force a s j i := by
  simp only [Nat.testBit_and,Nat.testBit_xor,cmask_eq,mk,Nat.testBit_two_pow_sub_one,hi,decide_true]
  rw [hc i hi,test_ncol n s j k i hi hk]
  by_cases h : i< 2
  · have ht : (3:ℕ).testBit i = true := by interval_cases i <;> decide
    simp [ht,force,h]
  · have ht : (3:ℕ).testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 3< 2^2) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ht,force,h]

theorem bCol_sound (n s k j C : ℕ) (u v : ℤ) (a : ℕ → ℤ)
    (hk : n ≤ 2^k) (hc : ∀ i< n, C.testBit i = actualBorrow a s j i)
    (h0 : a 0=u) (h1 : a 1=v)
    (ha : ∀ i, 2 ≤ i → a i = Int.xor (a (i-1)) (↑(s+i)) - a (i-2)) :
    ∀ i< n, (bCol n s k j C u v).testBit i = (a i).testBit j := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hin
    let F := (C ^^^ nCol n s j k) &&& (cmask n ^^^ 3)
    let W := F ^^^ (F <<< 1) ^^^ seed (u.testBit j) (v.testBit j)
    have hp := pref_bit n W k i hin hk
    change Bool.xor ((bCol n s k j C u v).testBit i)
      (decide (3 ≤ i) && (bCol n s k j C u v).testBit (i-3)) = W.testBit i at hp
    have wf : W.testBit i = Bool.xor (Bool.xor (force a s j i)
      (decide (1 ≤ i) && force a s j (i-1)))
      (if i=0 then u.testBit j else if i=1 then v.testBit j else if i=2 then Bool.xor (u.testBit j) (v.testBit j) else false) := by
      simp only [W,Nat.testBit_xor,Nat.testBit_shiftLeft,seed_bit]
      rw [force_col n s k j C a hk hc i hin, force_col n s k j C a hk hc (i-1) (by omega)]
    rw [wf] at hp
    by_cases hs : i< 3
    · interval_cases i
      · simpa [force,h0] using hp
      · simpa [force,h1] using hp
      · have h := force_rec a s ha j 2 (by omega)
        simp [force] at hp
        rw [h,h0,h1]
        simp [force] at ⊢
        generalize actualBorrow a s j 2 = q at hp ⊢
        generalize u.testBit j = r at hp ⊢
        generalize v.testBit j = t at hp ⊢
        generalize (s+2).testBit j = z at hp ⊢
        cases q <;> cases r <;> cases t <;> cases z <;> simp_all
    · have hge : 3 ≤ i := by omega
      rw [ih (i-3) (by omega) (by omega)] at hp
      simp only [hge,decide_true,Bool.true_and,show 1 ≤ i by omega,show i≠ 0 by omega,show i≠ 1 by omega,show i≠ 2 by omega,if_false,Bool.xor_false] at hp
      have h := force_rec3 a s ha j i hge
      rw [← h] at hp
      generalize (bCol n s k j C u v).testBit i = b at hp ⊢
      generalize (a i).testBit j = d at hp ⊢
      generalize (a (i-3)).testBit j = e at hp
      cases b <;> cases d <;> cases e <;> simp_all
end DottyXor
namespace DottyXor
open OeisA182510
theorem nat_xor_close (x n : ℕ) (hn : n < 2^31) :
    -2147483648 < (↑(x ^^^ n) : ℤ) - ↑x ∧ (↑(x ^^^ n) : ℤ) - ↑x < 2147483648 := by
  have h : (x ^^^ n) >>> 31 = x >>> 31 := by
    rw [Nat.shiftRight_xor_distrib]
    rw [show n >>> 31 = 0 by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hn]
    simp
  simp only [Nat.shiftRight_eq_div_pow] at h
  have h1 := Nat.div_add_mod x (2^31)
  have h2 := Nat.div_add_mod (x ^^^ n) (2^31)
  have h3 := Nat.mod_lt x (by decide : 0< 2^31)
  have h4 := Nat.mod_lt (x ^^^ n) (by decide : 0< 2^31)
  norm_num at h h1 h2 h3 h4
  omega
theorem int_xor_close (x : ℤ) (n : ℕ) (hn : n < 2^31) :
    -2147483648 < Int.xor x (↑n) - x ∧ Int.xor x (↑n) - x < 2147483648 := by
  cases x with
  | ofNat x => exact nat_xor_close x n hn
  | negSucc x =>
    have h := nat_xor_close x n hn
    change -2147483648 < Int.negSucc (x ^^^ n) - Int.negSucc x ∧
      Int.negSucc (x ^^^ n) - Int.negSucc x < 2147483648
    simp only [Int.negSucc_eq] at *
    omega
def f (n : ℕ) := Int.xor (a (n-1)) (↑n) - a (n-1)
theorem rec_f (n : ℕ) : a (n+2) = a (n+1)-a n+f (n+2) := by
  simp only [f,show n+2-1=n+1 by omega]
  change Int.xor (a (n+1)) (↑(n+2)) - a n = _
  ring
theorem rec3 (n : ℕ) : a (n+3)+a n=f (n+2)+f (n+3) := by
  rw [show n+3=(n+1)+2 by omega,rec_f (n+1)]
  rw [rec_f n]
  ring
theorem bound_a (n : ℕ) (hn : n< 2^31) :
    -(2147483648:ℤ)*(↑n+1) ≤ a n ∧ a n ≤ (2147483648:ℤ)*(↑n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n< 3
    · interval_cases n <;> decide
    · have h3 : n-3< n := by omega
      have ih' := ih (n-3) h3 (by omega)
      have hr := rec3 (n-3)
      have h2 := int_xor_close (a (n-2)) (n-1) (by omega)
      have h1 := int_xor_close (a (n-1)) n hn
      rw [show n-3+3=n by omega,show n-3+2=n-1 by omega] at hr
      change a n+a (n-3)=f (n-1)+f n at hr
      simp only [f,show n-1-1=n-2 by omega] at hr
      omega
end DottyXor
namespace DottyXor
def digit (x w i : ℕ) : ℕ := (x >>> (w*i)) % 2^w
theorem digit_bit (x w i j : ℕ) :
    (digit x w i).testBit j = (decide (j< w) && x.testBit (w*i+j)) := by
  simp [digit, Nat.add_comm]

theorem shifted_bit (n x w k sh t : ℕ) (hw : 0 < w) (hk : n ≤ 2*w*2^k)
    (hx : x < 2^n) :
    ((x >>> sh) &&& onesFirst n w k).testBit t =
      (x.testBit (t+sh) && decide (t%(2*w)< w)) := by
  simp only [Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases ht : t< n
  · rw [test_ones n w k t hw ht hk,Nat.add_comm sh t]
  · have ht' : n ≤ t+sh := by omega
    have hh : x < 2^(t+sh) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) ht')
    rw [Nat.add_comm sh t]
    simp [Nat.testBit_lt_two_pow hh]

theorem digit_low (n x w k sh i : ℕ) (hw : 0 < w) (hk : n ≤ 2*w*2^k)
    (hx : x< 2^n) :
    digit ((x>>> sh) &&& onesFirst n w k) (2*w) i =
      ((x >>> (2*w*i+sh)) % 2^w) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit,shifted_bit n x w k sh (2*w*i+j) hw hk hx]
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hj : j< 2*w
  · have e : (2*w*i+j)%(2*w)=j := by simp [Nat.mul_comm (2*w) i,Nat.mod_eq_of_lt hj]
    rw [e]
    simp [hj,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Bool.and_comm]
  · have hh : ¬j< w := by omega
    simp [hj,hh]

theorem highbit_zero (n x w k sh i : ℕ) (hw : 0 < w) (hk : n ≤ 2*w*2^k)
    (hx : x< 2^n) (hi : 0 < i) :
    ((x>>> sh) &&& onesFirst n w k).testBit (2*w*i-1)=false := by
  rw [shifted_bit n x w k sh _ hw hk hx]
  have e : 2*w*i-1 = (2*w)*(i-1)+(2*w-1) := by
    have h : i=(i-1)+1 := by omega
    conv_lhs => rw [h]
    rw [Nat.mul_add]; omega
  rw [e]
  have hv : 2*w-1 < 2*w := by omega
  simp [Nat.mul_comm (2*w) (i-1),Nat.mod_eq_of_lt hv,show ¬ 2*w-1 < w by omega]

theorem mod_half_lt (x b : ℕ) (hb : 0 < b) (h : x.testBit (b-1)=false) :
    x % 2^b < 2^(b-1) := by
  by_contra! hn
  obtain ⟨i,hi,ht⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hn
  rw [Nat.testBit_mod_two_pow] at ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  have he : i=b-1 := by omega
  subst i
  exact Bool.false_ne_true (h.symm.trans ht.2)

theorem no_carry_low (n x w k sh i : ℕ) (hw : 0 < w) (hk : n ≤ 2*w*2^k)
    (hx : x< 2^n) (hi : 0 < i) :
    ((x>>> sh) &&& onesFirst n w k) % 2^(2*w*i) < 2^(2*w*i-1) :=
  mod_half_lt _ _ (by positivity) (highbit_zero n x w k sh i hw hk hx hi)

theorem digit_pcStep (n x j k i : ℕ) (hk : j+1 ≤ k) (hn : n≤ 2^k) (hx : x< 2^n) :
    digit (pcStep n x j k) (2*2^j) i = digit x (2^j) (2*i) + digit x (2^j) (2*i+1) := by
  let w:=2^j
  have hw:0 < w:=by dsimp [w]; positivity
  have hh : n ≤ 2*w*2^k := by exact le_trans hn (Nat.le_mul_of_pos_left _ (by omega))
  let L:= (x>>> 0) &&& onesFirst n w k
  let U:= (x>>> w) &&& onesFirst n w k
  have e : pcStep n x j k = L+U := by
    simp [pcStep,L,U,w,Nat.shiftLeft_eq]
  rw [e]
  have hl : digit L (2*w) i = digit x w (2*i) := by
    rw [digit_low n x w k 0 i hw hh hx]
    simp [digit,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have hu : digit U (2*w) i = digit x w (2*i+1) := by
    rw [digit_low n x w k w i hw hh hx]
    unfold digit
    congr 2 <;> ring
  have hc : L % 2^(2*w*i)+ U % 2^(2*w*i) < 2^(2*w*i) := by
    by_cases h : i=0
    · simp [h, Nat.mod_one]
    · have hi : 0 < i := by omega
      have hL := no_carry_low n x w k 0 i hw hh hx hi
      have hU := no_carry_low n x w k w i hw hh hx hi
      change L % 2^(2*w*i)< 2^(2*w*i-1) at hL
      change U % 2^(2*w*i)< 2^(2*w*i-1) at hU
      have hp : 2^(2*w*i)=2^(2*w*i-1)*2 := by
        have hpos : 0 < 2*w*i := by positivity
        conv_lhs => rw [show 2*w*i=(2*w*i-1)+1 by omega,pow_succ]
      omega
  have hb : digit L (2*w) i + digit U (2*w) i < 2^(2*w) := by
    rw [hl,hu]
    have h1 : digit x w (2*i)< 2^w := Nat.mod_lt _ (by positivity)
    have h2 : digit x w (2*i+1)< 2^w := Nat.mod_lt _ (by positivity)
    have hp : 2^w+2^w≤ 2^(2*w) := by
      have h : w+1≤ 2*w := by omega
      simpa [pow_succ,Nat.mul_two] using (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    omega
  change digit (L+U) (2*w) i = digit x w (2*i)+digit x w (2*i+1)
  calc
    digit (L+U) (2*w) i = digit L (2*w) i + digit U (2*w) i := by
      simp only [digit,Nat.shiftRight_eq_div_pow] at hb ⊢
      rw [Nat.add_div_eq_of_add_mod_lt hc,Nat.add_mod_of_add_mod_lt hb]
    _ = _ := by rw [hl,hu]
def bitVal (x i : ℕ) : ℕ := if x.testBit i then 1 else 0
theorem digit_one (x i : ℕ) : digit x 1 i = bitVal x i := by
  have h : (x >>> i)%2 < 2 := Nat.mod_lt _ (by decide)
  rw [digit, Nat.one_mul, show 2^1=2 by decide,bitVal]
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow] at *
  split_ifs with hb
  · simpa using hb
  · simp only [decide_eq_true_eq] at hb
    omega

theorem digit_bounds_lt (x n w : ℕ) (hw : 0< w)
    (h : ∀ i, digit x w i < 2^(min w (n-w*i))) : x< 2^n := by
  by_contra! hh
  obtain ⟨t,ht,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hh
  let i:=t/w
  let j:=t%w
  have hj : j< w := Nat.mod_lt _ hw
  have he : w*i+j=t := Nat.div_add_mod _ _
  have hge : min w (n-w*i) ≤ j := by omega
  have hb' : (digit x w i).testBit j = true := by
    rw [digit_bit,he,hb]
    simp [hj]
  have hlt : digit x w i < 2^j := lt_of_lt_of_le (h i) (Nat.pow_le_pow_right (by decide) hge)
  rw [Nat.testBit_lt_two_pow hlt] at hb'
  contradiction

theorem sum_bits_bound (x n w i : ℕ) (hx : x< 2^n) :
    ∑ t ∈ Finset.range w, bitVal x (w*i+t) ≤ min w (n-w*i) := by
  let m:=min w (n-w*i)
  have hm : m≤ w := min_le_left _ _
  have e : w=m+(w-m) := by omega
  rw [show (Finset.range w) = Finset.range (m+(w-m)) by rw [← e],Finset.sum_range_add]
  have hz : (∑ t ∈ Finset.range (w-m), bitVal x (w*i+(m+t)))=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have ht' : t< w-m := Finset.mem_range.mp ht
    have hpos : n≤ w*i+(m+t) := by dsimp [m]; omega
    have hl : x< 2^(w*i+(m+t)) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hpos)
    simp [bitVal,Nat.testBit_lt_two_pow hl]
  have hh : (∑ t ∈ Finset.range m, bitVal x (w*i+t))≤ m := by
    calc
      _ ≤ ∑ t ∈ Finset.range m, 1 := Finset.sum_le_sum (fun _ _ => by simp [bitVal]; split_ifs <;> omega)
      _ = m := by simp
  rw [hz,add_zero]
  exact hh

theorem pc_sound_aux (n k x j : ℕ) (hn : n≤ 2^k) (hx : x< 2^n) (hj : j≤ k) :
    pc n k x j < 2^n ∧
      ∀ i, digit (pc n k x j) (2^j) i = ∑ t ∈ Finset.range (2^j), bitVal x (2^j*i+t) := by
  induction j with
  | zero => simp [pc,digit_one,hx]
  | succ j ih =>
    have h := ih (by omega)
    have he : ∀ i, digit (pc n k x (j+1)) (2^(j+1)) i =
      ∑ t ∈ Finset.range (2^(j+1)), bitVal x (2^(j+1)*i+t) := by
      intro i
      simp only [pc]
      rw [show 2^(j+1)=2*2^j by simp [pow_succ,Nat.mul_comm],digit_pcStep n (pc n k x j) j k i hj hn h.1,
          h.2 (2*i),h.2 (2*i+1)]
      rw [show 2 * 2^j = 2^j + 2^j by omega,Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro a ha
        congr 1 <;> ring
      · apply Finset.sum_congr rfl
        intro a ha
        congr 1 <;> ring
    refine ⟨digit_bounds_lt _ n (2^(j+1)) (by positivity) ?_,he⟩
    intro i
    rw [he]
    exact lt_of_le_of_lt (sum_bits_bound x n _ i hx) Nat.lt_two_pow_self

theorem pop_correct (n k x : ℕ) (hn : n≤ 2^k) (hx : x< 2^n) :
    pc n k x k = ∑ i ∈ Finset.range n, bitVal x i := by
  have h := pc_sound_aux n k x k hn hx (le_refl k)
  have he := h.2 0
  have hlt : pc n k x k < 2^(2^k) := lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide) hn)
  simp [digit,Nat.mod_eq_of_lt hlt] at he
  rw [he,show 2^k=n+(2^k-n) by omega,Finset.sum_range_add]
  have hz : (∑ i ∈ Finset.range (2^k-n), bitVal x (n+i))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [bitVal,Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (show n≤ n+i by omega)))]
  simp [hz]
end DottyXor
namespace DottyXor
def rval (x : ℤ) : ℕ → ℕ
  | 0 => if x.testBit 0 then 1 else 0
  | j+1 => rval x j + (if x.testBit (j+1) then 2^(j+1) else 0)

theorem rval_lt (x : ℤ) (j : ℕ) : rval x j < 2^(j+1) := by
  induction j with
  | zero => simp [rval]; split_ifs <;> decide
  | succ j ih =>
    simp only [rval,pow_succ (2:ℕ) (j+1+1-1)]
    rw [show 2^(j+1+1) = 2^(j+1)*2 by rw [pow_succ]]
    split_ifs <;> omega

theorem rval_decomp (x : ℤ) (j : ℕ) :
    x = (2:ℤ)^(j+1) * hi x (j+1) + (rval x j : ℤ) := by
  induction j with
  | zero =>
    have h := Int.bodd_add_div2 x
    simp only [hi,rval,pow_one]
    rw [← bit_hi x 0]
    cases hb : Int.bodd x <;> simp [hb,hi] at h ⊢ <;> omega
  | succ j ih =>
    have h := Int.bodd_add_div2 (hi x (j+1))
    rw [bit_hi] at h
    change (bif (x.testBit (j+1)) then 1 else 0) + 2 * hi x (j+2) = hi x (j+1) at h
    rw [← h] at ih
    simp only [rval,Nat.cast_add,pow_succ (2:ℤ) (j+1)] 
    cases hb : x.testBit (j+1) <;> simp [hb] at ih ⊢ <;> nlinarith

theorem rval_top (x : ℤ) (j : ℕ) : (rval x j).testBit j = x.testBit j := by
  cases j with
  | zero =>
    simp [rval]
    cases h : x.testBit 0 <;> simp [h]
  | succ j =>
    unfold rval
    by_cases h : x.testBit (j+1) = true
    · simp [h]
      have hh := rval_lt x j
      rw [Nat.add_comm,Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hh]
      rfl
    · have hf : x.testBit (j+1)=false := Bool.eq_false_of_not_eq_true h
      simp [hf,Nat.testBit_lt_two_pow (rval_lt x j)]

theorem sign_bit (x : ℤ) (j : ℕ) (hl : -(2:ℤ)^j ≤ x) (hu : x < (2:ℤ)^j) :
    x.testBit j = decide (x< 0) := by
  cases x with
  | ofNat x =>
    have hh : x< 2^j := by
      change (x:ℤ)<(2:ℤ)^j at hu
      exact_mod_cast hu
    change x.testBit j = decide ((x:ℤ)< 0)
    simp [Nat.testBit_lt_two_pow hh]
  | negSucc x =>
    have hh : x< 2^j := by
      have h1 : (x:ℤ)<(2:ℤ)^j := by simp [Int.negSucc_eq] at hl; omega
      exact_mod_cast h1
    change (!(x.testBit j)) = decide (Int.negSucc x< 0)
    simp [Nat.testBit_lt_two_pow hh]

theorem rval_signed (x : ℤ) (j : ℕ) (hl : -(2:ℤ)^j ≤ x) (hu : x < (2:ℤ)^j) :
    signed j (rval x j) = x := by
  have h := rval_decomp x j
  have hlt := rval_lt x j
  have hr : (rval x j : ℤ)<(2:ℤ)^(j+1) := by exact_mod_cast hlt
  have hp : (0:ℤ)< 2^j := by positivity
  have hp2 : (2:ℤ)^(j+1)=2^j*2 := by ring
  have hnn : (0:ℤ) ≤ (rval x j : ℤ) := by positivity
  rw [hp2] at h hr
  unfold signed
  rw [rval_top,sign_bit x j hl hu]
  by_cases hx : x< 0
  · have hq : hi x (j+1) = -1 := by
      by_contra! hq
      rcases lt_or_gt_of_ne hq with hh|hh <;> nlinarith
    rw [hq] at h
    simp [hx,hp2]
    linarith
  · have hq : hi x (j+1)=0 := by
      by_contra! hq
      rcases lt_or_gt_of_ne hq with hh|hh <;> nlinarith
    rw [hq] at h
    simp [hx]
    linarith

theorem rval_zero_iff (x : ℤ) (j : ℕ) (hl : -(2:ℤ)^j ≤ x) (hu : x < (2:ℤ)^j) :
    rval x j=0 ↔ x=0 := by
  constructor
  · intro h
    have he := rval_signed x j hl hu
    simp [h,signed] at he
    exact he.symm
  · rintro rfl
    induction j with
    | zero => decide
    | succ j ih => simp [rval,ih,Int.testBit]
end DottyXor
namespace DottyXor
theorem col_sound (n s k : ℕ) (u v : ℤ) (a : ℕ → ℤ)
    (hn : 2≤ n) (hk : n≤ 2^k) (h0 : a 0=u) (h1 : a 1=v)
    (ha : ∀ i, 2 ≤ i → a i = Int.xor (a (i-1)) (↑(s+i)) - a (i-2)) (j : ℕ) :
    let z := colIter n s k u v j
    (∀ i< n, z.borrow.testBit i = actualBorrow a s (j+1) i) ∧
    (∀ i< n, z.neg.testBit i = (a i).testBit j) ∧
    (∀ i< n, z.nz.testBit i = decide (rval (a i) j ≠ 0)) ∧
    z.e0 = rval (a (n-2)) j ∧ z.e1 = rval (a (n-1)) j := by
  induction j with
  | zero =>
    have hc : ∀ i< n, (0:ℕ).testBit i = actualBorrow a s 0 i := by
      intro i hi
      simp [actualBorrow,borrow]
    have hb := bCol_sound n s k 0 0 u v a hk hc h0 h1 ha
    have hnext := bNext_sound n s k 0 0 (bCol n s k 0 0 u v) a hk hc hb
    refine ⟨hnext,hb,?_,?_,?_⟩
    · intro i hi
      change (bCol n s k 0 0 u v).testBit i = _
      rw [hb i hi]
      cases h : (a i).testBit 0 <;> simp [rval,h]
    · change (if (bCol n s k 0 0 u v).testBit (n-2) then 1 else 0) = _
      rw [hb _ (by omega)]
      rfl
    · change (if (bCol n s k 0 0 u v).testBit (n-1) then 1 else 0) = _
      rw [hb _ (by omega)]
      rfl
  | succ j ih =>
    let z := colIter n s k u v j
    change (∀ i< n, z.borrow.testBit i = _) ∧ _ at ih
    let b := bCol n s k (j+1) z.borrow u v
    have hb : ∀ i< n, b.testBit i = (a i).testBit (j+1) :=
      bCol_sound n s k (j+1) z.borrow u v a hk ih.1 h0 h1 ha
    have hnext := bNext_sound n s k (j+1) z.borrow b a hk ih.1 hb
    refine ⟨hnext,hb,?_,?_,?_⟩
    · intro i hi
      change (z.nz ||| b).testBit i = _
      rw [Nat.testBit_or,ih.2.2.1 i hi,hb i hi]
      cases h : (a i).testBit (j+1) <;> simp [rval,h]
    · change z.e0 + (if b.testBit (n-2) then 1 <<< (j+1) else 0) = _
      rw [ih.2.2.2.1,hb _ (by omega)]
      simp [rval,Nat.shiftLeft_eq]
    · change z.e1 + (if b.testBit (n-1) then 1 <<< (j+1) else 0) = _
      rw [ih.2.2.2.2,hb _ (by omega)]
      simp [rval,Nat.shiftLeft_eq]

def nc (s n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (if OeisA182510.a (s+i) ≠ 0 then 1 else 0)
def mc (s n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (if OeisA182510.a (s+i) < 0 then 1 else 0)

theorem shifted_rec (s i : ℕ) (hi : 2 ≤ i) :
    OeisA182510.a (s+i) = Int.xor (OeisA182510.a (s+(i-1))) (↑(s+i)) - OeisA182510.a (s+(i-2)) := by
  conv_lhs => rw [show s+i=(s+i-2)+2 by omega, OeisA182510.a]
  rw [show s+i-2+1=s+(i-1) by omega, show s+i-2=s+(i-2) by omega]
  congr 2 <;> omega

theorem trunc_lt (n x : ℕ) : ctrunc n x < 2^n := by
  rw [ctrunc_eq]
  change x &&& mk n < 2^n
  apply lt_of_le_of_lt Nat.and_le_right
  unfold mk
  have hp : 0 < (2:ℕ)^n := by positivity
  omega

theorem cstats_correct (n s k j : ℕ) (hk : n+2≤ 2^k)
    (hr : ∀ i< n+2, -(2:ℤ)^j ≤ OeisA182510.a (s+i) ∧ OeisA182510.a (s+i)<(2:ℤ)^j) :
    cstats n s k j (OeisA182510.a s) (OeisA182510.a (s+1)) =
      (OeisA182510.a (s+n), OeisA182510.a (s+n+1), nc s n, mc s n) := by
  let a := fun i => OeisA182510.a (s+i)
  let z := colIter (n+2) s k (a 0) (a 1) j
  have h := col_sound (n+2) s k (a 0) (a 1) a (by omega) hk rfl rfl (shifted_rec s) j
  change (∀ i< n+2, z.borrow.testBit i = _) ∧ _ at h
  have h0 : signed j z.e0 = OeisA182510.a (s+n) := by
    rw [h.2.2.2.1,show n+2-2=n by omega]
    exact rval_signed _ _ (hr n (by omega)).1 (hr n (by omega)).2
  have h1 : signed j z.e1 = OeisA182510.a (s+n+1) := by
    rw [h.2.2.2.2,show n+2-1=n+1 by omega]
    exact rval_signed _ _ (hr (n+1) (by omega)).1 (hr (n+1) (by omega)).2
  have hnz : pc n k (ctrunc n z.nz) k = nc s n := by
    rw [pop_correct n k _ (by omega) (trunc_lt n _),nc]
    apply Finset.sum_congr rfl
    intro i hi
    have hin := Finset.mem_range.mp hi
    rw [bitVal,ctrunc_eq,test_trunc,h.2.2.1 i (by omega)]
    simp [hin,rval_zero_iff _ _ (hr i (by omega)).1 (hr i (by omega)).2,a]
  have hneg : pc n k (ctrunc n z.neg) k = mc s n := by
    rw [pop_correct n k _ (by omega) (trunc_lt n _),mc]
    apply Finset.sum_congr rfl
    intro i hi
    have hin := Finset.mem_range.mp hi
    rw [bitVal,ctrunc_eq,test_trunc,h.2.1 i (by omega)]
    simp [hin,sign_bit _ _ (hr i (by omega)).1 (hr i (by omega)).2,a]
  change (signed j z.e0, signed j z.e1, pc n k (ctrunc n z.nz) k, pc n k (ctrunc n z.neg) k) = _
  rw [h0,h1,hnz,hneg]

end DottyXor
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace DottyXor
theorem c0 : cstats 4194302 0 22 62 (0) (1) = ((-6529174605), (-15822021321), 4194294, 2097120) := by decide +kernel
theorem c1 : cstats 4194302 4194302 22 62 (-6529174605) (-15822021321) = ((-36278335192), (-90166332418), 4194302, 2097148) := by decide +kernel
theorem c2 : cstats 4194302 8388604 22 62 (-36278335192) (-90166332418) = ((-90966065152), (77917585405), 4194302, 2097149) := by decide +kernel
theorem c3 : cstats 4194302 12582906 22 62 (-90966065152) (77917585405) = ((184278102961), (55112047935), 4194302, 2097151) := by decide +kernel
theorem c4 : cstats 4194302 16777208 22 62 (184278102961) (55112047935) = ((560776644896), (83310081024), 4194302, 2097138) := by decide +kernel
theorem c5 : cstats 4194302 20971510 22 62 (560776644896) (83310081024) = ((-593057808384), (-533674852363), 4194302, 2097173) := by decide +kernel
theorem c6 : cstats 4194302 25165812 22 62 (-593057808384) (-533674852363) = ((112203183027), (600472231231), 4194302, 2097152) := by decide +kernel
theorem c7 : cstats 4194302 29360114 22 62 (112203183027) (600472231231) = ((458037168420), (-240808954882), 4194302, 2097150) := by decide +kernel
theorem c8 : cstats 4194302 33554416 22 62 (458037168420) (-240808954882) = ((523365253144), (-363331584023), 4194302, 2097139) := by decide +kernel
theorem c9 : cstats 4194302 37748718 22 62 (523365253144) (-363331584023) = ((-662988082223), (154449943871), 4194302, 2097157) := by decide +kernel
theorem c10 : cstats 4194302 41943020 22 62 (-662988082223) (154449943871) = ((933776099572), (425900831744), 4194302, 2097151) := by decide +kernel
theorem c11 : cstats 4194302 46137322 22 62 (933776099572) (425900831744) = ((-1144558452744), (-1083422277695), 4194302, 2097149) := by decide +kernel
theorem c12 : cstats 4194302 50331624 22 62 (-1144558452744) (-1083422277695) = ((-84190907437), (1205609635135), 4194302, 2097152) := by decide +kernel
theorem c13 : cstats 4194302 54525926 22 62 (-84190907437) (1205609635135) = ((886552430840), (106781406206), 4194302, 2097149) := by decide +kernel
theorem c14 : cstats 4194302 58720228 22 62 (886552430840) (106781406206) = ((-778043392024), (-917776629827), 4194302, 2097150) := by decide +kernel
theorem c15 : cstats 4194302 62914530 22 62 (-778043392024) (-917776629827) = ((-104575224943), (731519065415), 4194302, 2097152) := by decide +kernel
theorem c16 : cstats 4194302 67108832 22 62 (-104575224943) (731519065415) = ((-954558281536), (-2393191549952), 4194302, 2097152) := by decide +kernel
theorem c17 : cstats 4194302 71303134 22 62 (-954558281536) (-2393191549952) = ((-2294015852648), (878748630997), 4194302, 2097152) := by decide +kernel
theorem c18 : cstats 4194302 75497436 22 62 (-2294015852648) (878748630997) = ((2725304906691), (2477691706679), 4194302, 2097151) := by decide +kernel
theorem c19 : cstats 4194302 79691738 22 62 (2725304906691) (2477691706679) = ((-166830241596), (-3315619662850), 4194302, 2097150) := by decide +kernel
theorem c20 : cstats 4194302 83886040 22 62 (-166830241596) (-3315619662850) = ((-3089490772192), (-138734993335), 4194302, 2097166) := by decide +kernel
theorem c21 : cstats 4194302 88080342 22 62 (-3089490772192) (-138734993335) = ((2757903037377), (2242793905591), 4194302, 2097160) := by decide +kernel
theorem c22 : cstats 4194302 92274644 22 62 (2757903037377) (2242793905591) = ((-1089203828620), (-4769482869760), 4194302, 2097150) := by decide +kernel
theorem c23 : cstats 4194302 96468946 22 62 (-1089203828620) (-4769482869760) = ((-3785174810976), (-851343048575), 4194302, 2097152) := by decide +kernel
theorem c24 : cstats 4194302 100663248 22 62 (-3785174810976) (-851343048575) = ((1664414430147), (4169388727735), 4194302, 2097152) := by decide +kernel
theorem c25 : cstats 4194302 104857550 22 62 (1664414430147) (4169388727735) = ((2913558890440), (-502684519410), 4194302, 2097150) := by decide +kernel
theorem c26 : cstats 4194302 109051852 22 62 (2913558890440) (-502684519410) = ((-3614634410336), (-2671415132035), 4194302, 2097151) := by decide +kernel
theorem c27 : cstats 4194302 113246154 22 62 (-3614634410336) (-2671415132035) = ((725645308865), (3285028118079), 4194302, 2097152) := by decide +kernel
theorem c28 : cstats 4194302 117440456 22 62 (725645308865) (3285028118079) = ((3697176512448), (618436162704), 4194302, 2097149) := by decide +kernel
theorem c29 : cstats 4194302 121634758 22 62 (3697176512448) (618436162704) = ((-2538308895072), (-3103944343435), 4194302, 2097150) := by decide +kernel
theorem c30 : cstats 4194302 125829060 22 62 (-2538308895072) (-3103944343435) = ((-311991946301), (2865899707967), 4194302, 2097152) := by decide +kernel
theorem c31 : cstats 4194302 130023362 22 62 (-311991946301) (2865899707967) = ((3268757718980), (128289797262), 4194302, 2097151) := by decide +kernel
theorem c32 : cstats 4194302 134217664 22 62 (3268757718980) (128289797262) = ((-14681456509288), (-5828073488279), 4194302, 2097151) := by decide +kernel
theorem c33 : cstats 4194302 138411966 22 62 (-14681456509288) (-5828073488279) = ((9614667330369), (15551538601663), 4194302, 2097152) := by decide +kernel
theorem c34 : cstats 4194302 142606268 22 62 (9614667330369) (15551538601663) = ((6481129015252), (-10377753856784), 4194302, 2097150) := by decide +kernel
theorem c35 : cstats 4194302 146800570 22 62 (6481129015252) (-10377753856784) = ((-16463800828136), (-5372752428831), 4194302, 2097151) := by decide +kernel
theorem c36 : cstats 4194302 150994872 22 62 (-16463800828136) (-5372752428831) = ((13609104356163), (18180763229887), 4194302, 2097152) := by decide +kernel
theorem c37 : cstats 4194302 155189174 22 62 (13609104356163) (18180763229887) = ((6617649416280), (-12598805597074), 4194302, 2097150) := by decide +kernel
theorem c38 : cstats 4194302 159383476 22 62 (6617649416280) (-12598805597074) = ((-18788183441624), (-6563024600611), 4194302, 2097151) := by decide +kernel
theorem c39 : cstats 4194302 163577778 22 62 (-18788183441624) (-6563024600611) = ((16120938804289), (23555948355015), 4194302, 2097152) := by decide +kernel
theorem c40 : cstats 4194302 167772080 22 62 (16120938804289) (23555948355015) = ((6607469840576), (-16506454084624), 4194302, 2097150) := by decide +kernel
theorem c41 : cstats 4194302 171966382 22 62 (6607469840576) (-16506454084624) = ((-22030967636040), (-6843199913387), 4194302, 2097151) := by decide +kernel
theorem c42 : cstats 4194302 176160684 22 62 (-22030967636040) (-6843199913387) = ((15247818929523), (22182900997335), 4194302, 2097152) := by decide +kernel
theorem c43 : cstats 4194302 180354986 22 62 (15247818929523) (22182900997335) = ((2956013635780), (-17219032779794), 4194302, 2097150) := by decide +kernel
theorem c44 : cstats 4194302 184549288 22 62 (2956013635780) (-17219032779794) = ((-18970199458080), (-1134060109175), 4194302, 2097151) := by decide +kernel
theorem c45 : cstats 4194302 188743590 22 62 (-18970199458080) (-1134060109175) = ((17033703241137), (17510161128471), 4194302, 2097152) := by decide +kernel
theorem c46 : cstats 4194302 192937892 22 62 (17033703241137) (17510161128471) = ((1717557299412), (-15079753190416), 4194302, 2097152) := by decide +kernel
theorem c47 : cstats 4194302 197132194 22 62 (1717557299412) (-15079753190416) = ((-25574852526496), (-6928319118847), 4194302, 2097150) := by decide +kernel
theorem c48 : cstats 4194302 201326496 22 62 (-25574852526496) (-6928319118847) = ((23037983634739), (29583146425495), 4194302, 2097152) := by decide +kernel
theorem c49 : cstats 4194302 205520798 22 62 (23037983634739) (29583146425495) = ((5465440553320), (-23331308113026), 4194302, 2097150) := by decide +kernel
theorem c50 : cstats 4194302 209715100 22 62 (5465440553320) (-23331308113026) = ((-27997474128352), (-4392681995779), 4194302, 2097151) := by decide +kernel
theorem c51 : cstats 4194302 213909402 22 62 (-27997474128352) (-4392681995779) = ((22670579381553), (26327628323999), 4194302, 2097152) := by decide +kernel
theorem c52 : cstats 4194302 218103704 22 62 (22670579381553) (26327628323999) = ((4486913624160), (-22953283882112), 4194302, 2097150) := by decide +kernel
theorem c53 : cstats 4194302 222298006 22 62 (4486913624160) (-22953283882112) = ((-26871714546144), (-3161154649611), 4194302, 2097151) := by decide +kernel
theorem c54 : cstats 4194302 226492308 22 62 (-26871714546144) (-3161154649611) = ((23495615755763), (27280876182431), 4194302, 2097152) := by decide +kernel
theorem c55 : cstats 4194302 230686610 22 62 (23495615755763) (27280876182431) = ((4009035597924), (-24282693700738), 4194302, 2097150) := by decide +kernel
theorem c56 : cstats 4194302 234880912 22 62 (4009035597924) (-24282693700738) = ((-26557385015752), (-4082949422615), 4194302, 2097151) := by decide +kernel
theorem c57 : cstats 4194302 239075214 22 62 (-26557385015752) (-4082949422615) = ((21928137242065), (27075372063647), 4194302, 2097152) := by decide +kernel
theorem c58 : cstats 4194302 243269516 22 62 (21928137242065) (27075372063647) = ((5362155816820), (-21856657935488), 4194302, 2097150) := by decide +kernel
theorem c59 : cstats 4194302 247463818 22 62 (5362155816820) (-21856657935488) = ((-28307340919464), (-5966665874943), 4194302, 2097151) := by decide +kernel
theorem c60 : cstats 4194302 251658120 22 62 (-28307340919464) (-5966665874943) = ((22523577415123), (28313362832287), 4194302, 2097152) := by decide +kernel
theorem c61 : cstats 4194302 255852422 22 62 (22523577415123) (28313362832287) = ((5398549792632), (-22770764549250), 4194302, 2097150) := by decide +kernel
theorem c62 : cstats 4194302 260046724 22 62 (5398549792632) (-22770764549250) = ((-27866720895672), (-5137212898819), 4194302, 2097151) := by decide +kernel
theorem c63 : cstats 4194302 264241026 22 62 (-27866720895672) (-5137212898819) = ((22886921582033), (27553120066471), 4194302, 2097152) := by decide +kernel
theorem c64 : cstats 4194302 268435328 22 62 (22886921582033) (27553120066471) = ((6008254793344), (-41686370946176), 4194302, 2097150) := by decide +kernel
theorem c65 : cstats 4194302 272629630 22 62 (6008254793344) (-41686370946176) = ((-35219235144264), (2325951283605), 4194302, 2097153) := by decide +kernel
theorem c66 : cstats 4194302 276823932 22 62 (-35219235144264) (2325951283605) = ((43148597572739), (31257126706263), 4194302, 2097151) := by decide +kernel
theorem c67 : cstats 4194302 281018234 22 62 (43148597572739) (31257126706263) = ((-25041804425596), (-59154221042818), 4194302, 2097150) := by decide +kernel
theorem c68 : cstats 4194302 285212536 22 62 (-25041804425596) (-59154221042818) = ((-38303835357248), (29184248250249), 4194302, 2097152) := by decide +kernel
theorem c69 : cstats 4194302 289406838 22 62 (-38303835357248) (29184248250249) = ((68135895216769), (41255391140951), 4194302, 2097151) := by decide +kernel
theorem c70 : cstats 4194302 293601140 22 62 (68135895216769) (41255391140951) = ((-28516328110220), (-72881221733504), 4194302, 2097150) := by decide +kernel
theorem c71 : cstats 4194302 297795442 22 62 (-28516328110220) (-72881221733504) = ((-48174467120704), (10265575816577), 4194302, 2097152) := by decide +kernel
theorem c72 : cstats 4194302 301989744 22 62 (-48174467120704) (10265575816577) = ((58153971789955), (55424387587415), 4194302, 2097151) := by decide +kernel
theorem c73 : cstats 4194302 306184046 22 62 (58153971789955) (55424387587415) = ((-3524597086392), (-59883560176242), 4194302, 2097150) := by decide +kernel
theorem c74 : cstats 4194302 310378348 22 62 (-3524597086392) (-59883560176242) = ((-51541377547584), (4325279529853), 4194302, 2097152) := by decide +kernel
theorem c75 : cstats 4194302 314572650 22 62 (-51541377547584) (4325279529853) = ((54397167251585), (46323083451551), 4194302, 2097151) := by decide +kernel
theorem c76 : cstats 4194302 318766952 22 62 (54397167251585) (46323083451551) = ((-6444583450560), (-54065624320304), 4194302, 2097150) := by decide +kernel
theorem c77 : cstats 4194302 322961254 22 62 (-6444583450560) (-54065624320304) = ((-50423553588288), (5095836088693), 4194302, 2097152) := by decide +kernel
theorem c78 : cstats 4194302 327155556 22 62 (-50423553588288) (5095836088693) = ((57454244442755), (52417272945567), 4194302, 2097151) := by decide +kernel
theorem c79 : cstats 4194302 331349858 22 62 (57454244442755) (52417272945567) = ((-15131553265084), (-57008197011762), 4194302, 2097150) := by decide +kernel
theorem c80 : cstats 4194302 335544160 22 62 (-15131553265084) (-57008197011762) = ((-45715187300936), (10754434529193), 4194302, 2097152) := by decide +kernel
theorem c81 : cstats 4194302 339738462 22 62 (-45715187300936) (10754434529193) = ((54542306948225), (47695946258847), 4194302, 2097151) := by decide +kernel
theorem c82 : cstats 4194302 343932764 22 62 (54542306948225) (47695946258847) = ((-8491932283756), (-54900190152976), 4194302, 2097150) := by decide +kernel
theorem c83 : cstats 4194302 348127066 22 62 (-8491932283756) (-54900190152976) = ((-46197020555528), (14085227804001), 4194302, 2097152) := by decide +kernel
theorem c84 : cstats 4194302 352321368 22 62 (-46197020555528) (14085227804001) = ((60733485528707), (45739085338783), 4194302, 2097151) := by decide +kernel
theorem c85 : cstats 4194302 356515670 22 62 (60733485528707) (45739085338783) = ((-12561124389928), (-58483014961362), 4194302, 2097150) := by decide +kernel
theorem c86 : cstats 4194302 360709972 22 62 (-12561124389928) (-58483014961362) = ((-44259008837560), (13414856389597), 4194302, 2097152) := by decide +kernel
theorem c87 : cstats 4194302 364904274 22 62 (-44259008837560) (13414856389597) = ((65043434878593), (44673967003687), 4194302, 2097151) := by decide +kernel
theorem c88 : cstats 4194302 369098576 22 62 (65043434878593) (44673967003687) = ((-34492817044480), (-77420096194960), 4194302, 2097150) := by decide +kernel
theorem c89 : cstats 4194302 373292878 22 62 (-34492817044480) (-77420096194960) = ((-43918674622120), (35697662620629), 4194302, 2097152) := by decide +kernel
theorem c90 : cstats 4194302 377487180 22 62 (-43918674622120) (35697662620629) = ((79726552331763), (45629731444599), 4194302, 2097151) := by decide +kernel
theorem c91 : cstats 4194302 381681482 22 62 (79726552331763) (45629731444599) = ((-30516277113852), (-76093102295442), 4194302, 2097150) := by decide +kernel
theorem c92 : cstats 4194302 385875784 22 62 (-30516277113852) (-76093102295442) = ((-39169237710144), (30944522138185), 4194302, 2097152) := by decide +kernel
theorem c93 : cstats 4194302 390070086 22 62 (-39169237710144) (30944522138185) = ((72740502812529), (39748226717175), 4194302, 2097151) := by decide +kernel
theorem c94 : cstats 4194302 394264388 22 62 (72740502812529) (39748226717175) = ((-31795669857260), (-76807425821072), 4194302, 2097150) := by decide +kernel
theorem c95 : cstats 4194302 398458690 22 62 (-31795669857260) (-76807425821072) = ((-32869250495552), (58052522799169), 4194302, 2097152) := by decide +kernel
theorem c96 : cstats 4194302 402652992 22 62 (-32869250495552) (58052522799169) = ((92354460825715), (36879691879927), 4194302, 2097151) := by decide +kernel
theorem c97 : cstats 4194302 406847294 22 62 (92354460825715) (36879691879927) = ((-49055679607832), (-85545654225346), 4194302, 2097150) := by decide +kernel
theorem c98 : cstats 4194302 411041596 22 62 (-49055679607832) (-85545654225346) = ((-39710051267648), (44526844506301), 4194302, 2097152) := by decide +kernel
theorem c99 : cstats 4194302 415235898 22 62 (-39710051267648) (44526844506301) = ((75596521847409), (29175392966143), 4194302, 2097151) := by decide +kernel
theorem c100 : cstats 4194302 419430200 22 62 (75596521847409) (29175392966143) = ((-48406816584736), (-76450456996288), 4194302, 2097150) := by decide +kernel
theorem c101 : cstats 4194302 423624502 22 62 (-48406816584736) (-76450456996288) = ((-27719047836736), (48976174772405), 4194302, 2097152) := by decide +kernel
theorem c102 : cstats 4194302 427818804 22 62 (-27719047836736) (48976174772405) = ((76858571143667), (29312731256319), 4194302, 2097151) := by decide +kernel
theorem c103 : cstats 4194302 432013106 22 62 (76858571143667) (29312731256319) = ((-54363864921244), (-81799150897602), 4194302, 2097150) := by decide +kernel
theorem c104 : cstats 4194302 436207408 22 62 (-54363864921244) (-81799150897602) = ((-31226618442792), (56191564640425), 4194302, 2097152) := by decide +kernel
theorem c105 : cstats 4194302 440401710 22 62 (-31226618442792) (56191564640425) = ((88433826773393), (34938718983679), 4194302, 2097151) := by decide +kernel
theorem c106 : cstats 4194302 444596012 22 62 (88433826773393) (34938718983679) = ((-51288865469132), (-87053858835392), 4194302, 2097150) := by decide +kernel
theorem c107 : cstats 4194302 448790314 22 62 (-51288865469132) (-87053858835392) = ((-36430097151048), (52299900645505), 4194302, 2097152) := by decide +kernel
theorem c108 : cstats 4194302 452984616 22 62 (-36430097151048) (52299900645505) = ((89108455405971), (35907200554495), 4194302, 2097151) := by decide +kernel
theorem c109 : cstats 4194302 457178918 22 62 (89108455405971) (35907200554495) = ((-56381065098056), (-90842774964674), 4194302, 2097150) := by decide +kernel
theorem c110 : cstats 4194302 461373220 22 62 (-56381065098056) (-90842774964674) = ((-34958559146712), (54213019168381), 4194302, 2097152) := by decide +kernel
theorem c111 : cstats 4194302 465567522 22 62 (-34958559146712) (54213019168381) = ((90856255436753), (33194089846279), 4194302, 2097151) := by decide +kernel
theorem c112 : cstats 4194302 469761824 22 62 (90856255436753) (33194089846279) = ((-59431745975168), (-85165935495616), 4194302, 2097150) := by decide +kernel
theorem c113 : cstats 4194302 473956126 22 62 (-59431745975168) (-85165935495616) = ((-24803620680488), (61325262712981), 4194302, 2097152) := by decide +kernel
theorem c114 : cstats 4194302 478150428 22 62 (-24803620680488) (61325262712981) = ((86730167597059), (25389865833975), 4194302, 2097151) := by decide +kernel
theorem c115 : cstats 4194302 482344730 22 62 (86730167597059) (25389865833975) = ((-65362688963452), (-91462173002178), 4194302, 2097150) := by decide +kernel
theorem c116 : cstats 4194302 486539032 22 62 (-65362688963452) (-91462173002178) = ((-23991595037472), (66374244233353), 4194302, 2097152) := by decide +kernel
theorem c117 : cstats 4194302 490733334 22 62 (-23991595037472) (66374244233353) = ((91292077176833), (23260887455735), 4194302, 2097151) := by decide +kernel
theorem c118 : cstats 4194302 494927636 22 62 (91292077176833) (23260887455735) = ((-68023450563404), (-91651705211328), 4194302, 2097150) := by decide +kernel
theorem c119 : cstats 4194302 499121938 22 62 (-68023450563404) (-91651705211328) = ((-22691016864544), (67111212806209), 4194302, 2097152) := by decide +kernel
theorem c120 : cstats 4194302 503316240 22 62 (-22691016864544) (67111212806209) = ((86097700108291), (21505084692471), 4194302, 2097151) := by decide +kernel
theorem c121 : cstats 4194302 507510542 22 62 (86097700108291) (21505084692471) = ((-62848698643320), (-85194473540018), 4194302, 2097150) := by decide +kernel
theorem c122 : cstats 4194302 511704844 22 62 (-62848698643320) (-85194473540018) = ((-22775901188896), (64161019064381), 4194302, 2097152) := by decide +kernel
theorem c123 : cstats 4194302 515899146 22 62 (-22775901188896) (64161019064381) = ((87186692421633), (22832095369727), 4194302, 2097151) := by decide +kernel
theorem c124 : cstats 4194302 520093448 22 62 (87186692421633) (22832095369727) = ((-64381410571136), (-84821214038448), 4194302, 2097150) := by decide +kernel
theorem c125 : cstats 4194302 524287750 22 62 (-64381410571136) (-84821214038448) = ((-20253354488608), (64555094896693), 4194302, 2097152) := by decide +kernel
theorem c126 : cstats 4194302 528482052 22 62 (-20253354488608) (64555094896693) = ((84740305893379), (20315143870975), 4194302, 2097151) := by decide +kernel
theorem c127 : cstats 4194302 532676354 22 62 (84740305893379) (20315143870975) = ((-63913254941564), (-84605106719154), 4194302, 2097150) := by decide +kernel
theorem c128 : cstats 4194302 536870656 22 62 (-63913254941564) (-84605106719154) = ((-151460973114152), (-30942718595031), 4194302, 2097151) := by decide +kernel
theorem c129 : cstats 4194302 541064958 22 62 (-151460973114152) (-30942718595031) = ((174137281918977), (210013296466943), 4194302, 2097152) := by decide +kernel
theorem c130 : cstats 4194302 545259260 22 62 (174137281918977) (210013296466943) = ((28943136886292), (-174911105861712), 4194302, 2097150) := by decide +kernel
theorem c131 : cstats 4194302 549453562 22 62 (28943136886292) (-174911105861712) = ((-217969472828712), (-22128728477151), 4194302, 2097151) := by decide +kernel
theorem c132 : cstats 4194302 553647864 22 62 (-217969472828712) (-22128728477151) = ((211066601912323), (228524773284863), 4194302, 2097152) := by decide +kernel
theorem c133 : cstats 4194302 557842166 22 62 (211066601912323) (228524773284863) = ((10500165635608), (-218421288830034), 4194302, 2097150) := by decide +kernel
theorem c134 : cstats 4194302 562036468 22 62 (10500165635608) (-218421288830034) = ((-228185144816920), (-189184085475), 4194302, 2097152) := by decide +kernel
theorem c135 : cstats 4194302 566230770 22 62 (-228185144816920) (-189184085475) = ((190913357068289), (226159622036487), 4194302, 2097153) := by decide +kernel
theorem c136 : cstats 4194302 570425072 22 62 (190913357068289) (226159622036487) = ((41148536360448), (-186630779764816), 4194302, 2097150) := by decide +kernel
theorem c137 : cstats 4194302 574619374 22 62 (41148536360448) (-186630779764816) = ((-230940005627656), (-41633223543787), 4194302, 2097151) := by decide +kernel
theorem c138 : cstats 4194302 578813676 22 62 (-230940005627656) (-41633223543787) = ((188418081732659), (226210087902231), 4194302, 2097152) := by decide +kernel
theorem c139 : cstats 4194302 583007978 22 62 (188418081732659) (226210087902231) = ((51075619261956), (-183681093533266), 4194302, 2097150) := by decide +kernel
theorem c140 : cstats 4194302 587202280 22 62 (51075619261956) (-183681093533266) = ((-230123953451744), (-49877098696247), 4194302, 2097151) := by decide +kernel
theorem c141 : cstats 4194302 591396582 22 62 (-230123953451744) (-49877098696247) = ((171337516891249), (224059299142615), 4194302, 2097152) := by decide +kernel
theorem c142 : cstats 4194302 595590884 22 62 (171337516891249) (224059299142615) = ((49511013846548), (-187869642947664), 4194302, 2097150) := by decide +kernel
theorem c143 : cstats 4194302 599785186 22 62 (49511013846548) (-187869642947664) = ((-274453174939872), (-79680501715007), 4194302, 2097151) := by decide +kernel
theorem c144 : cstats 4194302 603979488 22 62 (-274453174939872) (-79680501715007) = ((186859713249395), (272839222434775), 4194302, 2097152) := by decide +kernel
theorem c145 : cstats 4194302 608173790 22 62 (186859713249395) (272839222434775) = ((85139097161256), (-192939163973698), 4194302, 2097150) := by decide +kernel
theorem c146 : cstats 4194302 612368092 22 62 (85139097161256) (-192939163973698) = ((-271639291882656), (-75156445729859), 4194302, 2097151) := by decide +kernel
theorem c147 : cstats 4194302 616562394 22 62 (-271639291882656) (-75156445729859) = ((190814388273777), (267643721293151), 4194302, 2097152) := by decide +kernel
theorem c148 : cstats 4194302 620756696 22 62 (190814388273777) (267643721293151) = ((72638783589792), (-192121979336256), 4194302, 2097150) := by decide +kernel
theorem c149 : cstats 4194302 624950998 22 62 (72638783589792) (-192121979336256) = ((-263334846786208), (-70717181793867), 4194302, 2097151) := by decide +kernel
theorem c150 : cstats 4194302 629145300 22 62 (-263334846786208) (-70717181793867) = ((190988468666547), (264324550435039), 4194302, 2097152) := by decide +kernel
theorem c151 : cstats 4194302 633339602 22 62 (190988468666547) (264324550435039) = ((74461397421476), (-184818236454466), 4194302, 2097150) := by decide +kernel
theorem c152 : cstats 4194302 637533904 22 62 (74461397421476) (-184818236454466) = ((-253362662532616), (-87408116767447), 4194302, 2097151) := by decide +kernel
theorem c153 : cstats 4194302 641728206 22 62 (-253362662532616) (-87408116767447) = ((167509677620497), (250390451790943), 4194302, 2097152) := by decide +kernel
theorem c154 : cstats 4194302 645922508 22 62 (167509677620497) (250390451790943) = ((82962953833780), (-172430292481600), 4194302, 2097150) := by decide +kernel
theorem c155 : cstats 4194302 650116810 22 62 (82962953833780) (-172430292481600) = ((-257269061117544), (-91342462000959), 4194302, 2097151) := by decide +kernel
theorem c156 : cstats 4194302 654311112 22 62 (-257269061117544) (-91342462000959) = ((146368288307475), (244574764082783), 4194302, 2097152) := by decide +kernel
theorem c157 : cstats 4194302 658505414 22 62 (146368288307475) (244574764082783) = ((96475076137272), (-148404866185282), 4194302, 2097150) := by decide +kernel
theorem c158 : cstats 4194302 662699716 22 62 (96475076137272) (-148404866185282) = ((-255651225790072), (-115064929526595), 4194302, 2097151) := by decide +kernel
theorem c159 : cstats 4194302 666894018 22 62 (-255651225790072) (-115064929526595) = ((133959473476881), (269975703988327), 4194302, 2097152) := by decide +kernel
theorem c160 : cstats 4194302 671088320 22 62 (133959473476881) (269975703988327) = ((145064934544576), (-120160389495360), 4194302, 2097150) := by decide +kernel
theorem c161 : cstats 4194302 675282622 22 62 (145064934544576) (-120160389495360) = ((-277668679378568), (-157186298750763), 4194302, 2097151) := by decide +kernel
theorem c162 : cstats 4194302 679476924 22 62 (-277668679378568) (-157186298750763) = ((112499031847491), (276539621976855), 4194302, 2097152) := by decide +kernel
theorem c163 : cstats 4194302 683671226 22 62 (112499031847491) (276539621976855) = ((164732801947844), (-103212398214210), 4194302, 2097150) := by decide +kernel
theorem c164 : cstats 4194302 687865528 22 62 (164732801947844) (-103212398214210) = ((-262464218326656), (-162891915340599), 4194302, 2097151) := by decide +kernel
theorem c165 : cstats 4194302 692059830 22 62 (-262464218326656) (-162891915340599) = ((105165895283521), (266607090674455), 4194302, 2097152) := by decide +kernel
theorem c166 : cstats 4194302 696254132 22 62 (105165895283521) (266607090674455) = ((162829699423540), (-107106876587584), 4194302, 2097150) := by decide +kernel
theorem c167 : cstats 4194302 700448434 22 62 (162829699423540) (-107106876587584) = ((-272189894943360), (-171173304348351), 4194302, 2097151) := by decide +kernel
theorem c168 : cstats 4194302 704642736 22 62 (-272189894943360) (-171173304348351) = ((98358489560643), (263173432093079), 4194302, 2097152) := by decide +kernel
theorem c169 : cstats 4194302 708837038 22 62 (98358489560643) (263173432093079) = ((166857695074568), (-95409516379442), 4194302, 2097150) := by decide +kernel
theorem c170 : cstats 4194302 713031340 22 62 (166857695074568) (-95409516379442) = ((-261778013413504), (-161066529075395), 4194302, 2097151) := by decide +kernel
theorem c171 : cstats 4194302 717225642 22 62 (-261778013413504) (-161066529075395) = ((102040568378945), (269175648889695), 4194302, 2097152) := by decide +kernel
theorem c172 : cstats 4194302 721419944 22 62 (102040568378945) (269175648889695) = ((159014870883584), (-111503429927024), 4194302, 2097150) := by decide +kernel
theorem c173 : cstats 4194302 725614246 22 62 (159014870883584) (-111503429927024) = ((-267867413012096), (-160009820320459), 4194302, 2097151) := by decide +kernel
theorem c174 : cstats 4194302 729808548 22 62 (-267867413012096) (-160009820320459) = ((109989613318979), (263298690789087), 4194302, 2097152) := by decide +kernel
theorem c175 : cstats 4194302 734002850 22 62 (109989613318979) (263298690789087) = ((170855428825348), (-101896376615666), 4194302, 2097150) := by decide +kernel
theorem c176 : cstats 4194302 738197152 22 62 (170855428825348) (-101896376615666) = ((-306794572275848), (-168850494599575), 4194302, 2097151) := by decide +kernel
theorem c177 : cstats 4194302 742391454 22 62 (-306794572275848) (-168850494599575) = ((130922260509249), (305879717981663), 4194302, 2097152) := by decide +kernel
theorem c178 : cstats 4194302 746585756 22 62 (130922260509249) (305879717981663) = ((170160050971860), (-133697404995152), 4194302, 2097150) := by decide +kernel
theorem c179 : cstats 4194302 750780058 22 62 (170160050971860) (-133697404995152) = ((-302645625479752), (-158138531590751), 4194302, 2097151) := by decide +kernel
theorem c180 : cstats 4194302 754974360 22 62 (-302645625479752) (-158138531590751) = ((143201018360387), (303458732158431), 4194302, 2097152) := by decide +kernel
theorem c181 : cstats 4194302 759168662 22 62 (143201018360387) (303458732158431) = ((156896944498968), (-145652463241234), 4194302, 2097150) := by decide +kernel
theorem c182 : cstats 4194302 763362964 22 62 (156896944498968) (-145652463241234) = ((-305372485116792), (-158028829569379), 4194302, 2097151) := by decide +kernel
theorem c183 : cstats 4194302 767557266 22 62 (-305372485116792) (-158028829569379) = ((155997823087169), (307692261289447), 4194302, 2097152) := by decide +kernel
theorem c184 : cstats 4194302 771751568 22 62 (155997823087169) (307692261289447) = ((149299168323392), (-159714488158160), 4194302, 2097150) := by decide +kernel
theorem c185 : cstats 4194302 775945870 22 62 (149299168323392) (-159714488158160) = ((-310341535786344), (-145734775090539), 4194302, 2097151) := by decide +kernel
theorem c186 : cstats 4194302 780140172 22 62 (-310341535786344) (-145734775090539) = ((158966954111539), (303539699002807), 4194302, 2097152) := by decide +kernel
theorem c187 : cstats 4194302 784334474 22 62 (158966954111539) (303539699002807) = ((137724436981060), (-159253467039698), 4194302, 2097150) := by decide +kernel
theorem c188 : cstats 4194302 788528776 22 62 (137724436981060) (-159253467039698) = ((-294048032089728), (-138891235437687), 4194302, 2097151) := by decide +kernel
theorem c189 : cstats 4194302 792723078 22 62 (-294048032089728) (-138891235437687) = ((159203697406257), (295353407451319), 4194302, 2097152) := by decide +kernel
theorem c190 : cstats 4194302 796917380 22 62 (159203697406257) (295353407451319) = ((117583426921300), (-190112286967760), 4194302, 2097150) := by decide +kernel
theorem c191 : cstats 4194302 801111682 22 62 (117583426921300) (-190112286967760) = ((-343187214297216), (-150207622818943), 4194302, 2097151) := by decide +kernel
theorem c192 : cstats 4194302 805305984 22 62 (-343187214297216) (-150207622818943) = ((213779762950451), (381331102970039), 4194302, 2097152) := by decide +kernel
theorem c193 : cstats 4194302 809500286 22 62 (213779762950451) (381331102970039) = ((201914426106792), (-181569177585794), 4194302, 2097150) := by decide +kernel
theorem c194 : cstats 4194302 813694588 22 62 (201914426106792) (-181569177585794) = ((-384286821705856), (-206248645503875), 4194302, 2097151) := by decide +kernel
theorem c195 : cstats 4194302 817888890 22 62 (-384286821705856) (-206248645503875) = ((189942912561457), (399916030439615), 4194302, 2097152) := by decide +kernel
theorem c196 : cstats 4194302 822083192 22 62 (189942912561457) (399916030439615) = ((212570294495136), (-192365047647360), 4194302, 2097150) := by decide +kernel
theorem c197 : cstats 4194302 826277494 22 62 (212570294495136) (-192365047647360) = ((-400537912600704), (-202439533800331), 4194302, 2097151) := by decide +kernel
theorem c198 : cstats 4194302 830471796 22 62 (-400537912600704) (-202439533800331) = ((185747669037363), (403014211809471), 4194302, 2097152) := by decide +kernel
theorem c199 : cstats 4194302 834666098 22 62 (185747669037363) (403014211809471) = ((218093425306276), (-195251651547266), 4194302, 2097150) := by decide +kernel
theorem c200 : cstats 4194302 838860400 22 62 (218093425306276) (-195251651547266) = ((-397980452514920), (-208998640921495), 4194302, 2097151) := by decide +kernel
theorem c201 : cstats 4194302 843054702 22 62 (-397980452514920) (-208998640921495) = ((185666651861329), (394878587449535), 4194302, 2097152) := by decide +kernel
theorem c202 : cstats 4194302 847249004 22 62 (185666651861329) (394878587449535) = ((208717046131316), (-183024500412544), 4194302, 2097150) := by decide +kernel
theorem c203 : cstats 4194302 851443306 22 62 (208717046131316) (-183024500412544) = ((-388081752469640), (-205992855874495), 4194302, 2097151) := by decide +kernel
theorem c204 : cstats 4194302 855637608 22 62 (-388081752469640) (-205992855874495) = ((194606139748947), (394365305303487), 4194302, 2097152) := by decide +kernel
theorem c205 : cstats 4194302 859831910 22 62 (194606139748947) (394365305303487) = ((199496846059896), (-194400476269698), 4194302, 2097150) := by decide +kernel
theorem c206 : cstats 4194302 864026212 22 62 (199496846059896) (-194400476269698) = ((-392248164348056), (-203635745106883), 4194302, 2097151) := by decide +kernel
theorem c207 : cstats 4194302 868220514 22 62 (-392248164348056) (-203635745106883) = ((175998210716433), (382451569341127), 4194302, 2097152) := by decide +kernel
theorem c208 : cstats 4194302 872414816 22 62 (175998210716433) (382451569341127) = ((203206443706688), (-178551812066432), 4194302, 2097150) := by decide +kernel
theorem c209 : cstats 4194302 876609118 22 62 (203206443706688) (-178551812066432) = ((-383261188550888), (-202797375040427), 4194302, 2097151) := by decide +kernel
theorem c210 : cstats 4194302 880803420 22 62 (-383261188550888) (-202797375040427) = ((180129465938755), (384379741221559), 4194302, 2097152) := by decide +kernel
theorem c211 : cstats 4194302 884997722 22 62 (180129465938755) (384379741221559) = ((206973805307972), (-175855193361538), 4194302, 2097150) := by decide +kernel
theorem c212 : cstats 4194302 889192024 22 62 (206973805307972) (-175855193361538) = ((-389428484762976), (-209838189587511), 4194302, 2097151) := by decide +kernel
theorem c213 : cstats 4194302 893386326 22 62 (-389428484762976) (-209838189587511) = ((177724133258305), (386741151150903), 4194302, 2097152) := by decide +kernel
theorem c214 : cstats 4194302 897580628 22 62 (177724133258305) (386741151150903) = ((212723126544372), (-179422180477056), 4194302, 2097150) := by decide +kernel
theorem c215 : cstats 4194302 901774930 22 62 (212723126544372) (-179422180477056) = ((-390456047299808), (-214468319522047), 4194302, 2097151) := by decide +kernel
theorem c216 : cstats 4194302 905969232 22 62 (-390456047299808) (-214468319522047) = ((166146092609859), (384002337748023), 4194302, 2097152) := by decide +kernel
theorem c217 : cstats 4194302 910163534 22 62 (166146092609859) (384002337748023) = ((221392371231560), (-162858890759282), 4194302, 2097150) := by decide +kernel
theorem c218 : cstats 4194302 914357836 22 62 (221392371231560) (-162858890759282) = ((-384341146332384), (-223730504576259), 4194302, 2097151) := by decide +kernel
theorem c219 : cstats 4194302 918552138 22 62 (-384341146332384) (-223730504576259) = ((159056930320961), (383012213568703), 4194302, 2097152) := by decide +kernel
theorem c220 : cstats 4194302 922746440 22 62 (159056930320961) (383012213568703) = ((231161597307968), (-156089888082928), 4194302, 2097150) := by decide +kernel
theorem c221 : cstats 4194302 926940742 22 62 (231161597307968) (-156089888082928) = ((-387172007931104), (-228624607227147), 4194302, 2097151) := by decide +kernel
theorem c222 : cstats 4194302 931135044 22 62 (-387172007931104) (-228624607227147) = ((155319369249603), (385910410524095), 4194302, 2097152) := by decide +kernel
theorem c223 : cstats 4194302 935329346 22 62 (155319369249603) (385910410524095) = ((218263814712644), (-151842685520626), 4194302, 2097150) := by decide +kernel
theorem c224 : cstats 4194302 939523648 22 62 (218263814712644) (-151842685520626) = ((-367648823045352), (-227831401426199), 4194302, 2097151) := by decide +kernel
theorem c225 : cstats 4194302 943717950 22 62 (-367648823045352) (-227831401426199) = ((134478493430721), (361332913157695), 4194302, 2097152) := by decide +kernel
theorem c226 : cstats 4194302 947912252 22 62 (134478493430721) (361332913157695) = ((233267481848148), (-131241354790544), 4194302, 2097150) := by decide +kernel
theorem c227 : cstats 4194302 952106554 22 62 (233267481848148) (-131241354790544) = ((-362292050914408), (-226978401627295), 4194302, 2097151) := by decide +kernel
theorem c228 : cstats 4194302 956300856 22 62 (-362292050914408) (-226978401627295) = ((139424802583491), (364642353231423), 4194302, 2097152) := by decide +kernel
theorem c229 : cstats 4194302 960495158 22 62 (139424802583491) (364642353231423) = ((230616568474072), (-137386932897298), 4194302, 2097150) := by decide +kernel
theorem c230 : cstats 4194302 964689460 22 62 (230616568474072) (-137386932897298) = ((-366847492877400), (-229564999543971), 4194302, 2097151) := by decide +kernel
theorem c231 : cstats 4194302 968883762 22 62 (-366847492877400) (-229564999543971) = ((135257962886081), (374503094826567), 4194302, 2097152) := by decide +kernel
theorem c232 : cstats 4194302 973078064 22 62 (135257962886081) (374503094826567) = ((227634271529536), (-139051534715280), 4194302, 2097150) := by decide +kernel
theorem c233 : cstats 4194302 977272366 22 62 (227634271529536) (-139051534715280) = ((-367235289836488), (-229624613186603), 4194302, 2097151) := by decide +kernel
theorem c234 : cstats 4194302 981466668 22 62 (-367235289836488) (-229624613186603) = ((137438027887603), (367602961430103), 4194302, 2097152) := by decide +kernel
theorem c235 : cstats 4194302 985660970 22 62 (137438027887603) (367602961430103) = ((225115612949060), (-139560639334802), 4194302, 2097150) := by decide +kernel
theorem c236 : cstats 4194302 989855272 22 62 (225115612949060) (-139560639334802) = ((-362604501397408), (-225934921706487), 4194302, 2097151) := by decide +kernel
theorem c237 : cstats 4194302 994049574 22 62 (-362604501397408) (-225934921706487) = ((135033634731057), (361218140223127), 4194302, 2097152) := by decide +kernel
theorem c238 : cstats 4194302 998243876 22 62 (135033634731057) (361218140223127) = ((227136499919444), (-132988416625040), 4194302, 2097150) := by decide +kernel
theorem c239 : cstats 4194302 1002438178 22 62 (227136499919444) (-132988416625040) = ((-368669322374944), (-230442041092991), 4194302, 2097151) := by decide +kernel
theorem c240 : cstats 4194302 1006632480 22 62 (-368669322374944) (-230442041092991) = ((138179077518515), (365867274549015), 4194302, 2097152) := by decide +kernel
theorem c241 : cstats 4194302 1010826782 22 62 (138179077518515) (365867274549015) = ((229019830496744), (-134456607574530), 4194302, 2097150) := by decide +kernel
theorem c242 : cstats 4194302 1015021084 22 62 (229019830496744) (-134456607574530) = ((-361707843088224), (-228349741902723), 4194302, 2097151) := by decide +kernel
theorem c243 : cstats 4194302 1019215386 22 62 (-361707843088224) (-228349741902723) = ((133847418451121), (361905234327327), 4194302, 2097152) := by decide +kernel
theorem c244 : cstats 4194302 1023409688 22 62 (133847418451121) (361905234327327) = ((229183227996640), (-129178562529792), 4194302, 2097150) := by decide +kernel
theorem c245 : cstats 4194302 1027603990 22 62 (229183227996640) (-129178562529792) = ((-359734448222048), (-229305493760907), 4194302, 2097151) := by decide +kernel
theorem c246 : cstats 4194302 1031798292 22 62 (-359734448222048) (-229305493760907) = ((128246110008435), (360302976644895), 4194302, 2097152) := by decide +kernel
theorem c247 : cstats 4194302 1035992594 22 62 (128246110008435) (360302976644895) = ((231993147435492), (-129167405681154), 4194302, 2097150) := by decide +kernel
theorem c248 : cstats 4194302 1040186896 22 62 (231993147435492) (-129167405681154) = ((-362060634386248), (-236358253685655), 4194302, 2097151) := by decide +kernel
theorem c249 : cstats 4194302 1044381198 22 62 (-362060634386248) (-236358253685655) = ((126092905329745), (364036494407455), 4194302, 2097152) := by decide +kernel
theorem c250 : cstats 4194302 1048575500 22 62 (126092905329745) (364036494407455) = ((238604918236660), (-126966855698944), 4194302, 2097150) := by decide +kernel
theorem c251 : cstats 4194302 1052769802 22 62 (238604918236660) (-126966855698944) = ((-366739321777960), (-238932704897919), 4194302, 2097151) := by decide +kernel
theorem c252 : cstats 4194302 1056964104 22 62 (-366739321777960) (-238932704897919) = ((129156341085267), (367921795643167), 4194302, 2097152) := by decide +kernel
theorem c253 : cstats 4194302 1061158406 22 62 (129156341085267) (367921795643167) = ((237573475968504), (-131058164369922), 4194302, 2097150) := by decide +kernel
theorem c254 : cstats 4194302 1065352708 22 62 (237573475968504) (-131058164369922) = ((-368924143120184), (-237624103021443), 4194302, 2097151) := by decide +kernel
theorem c255 : cstats 4194302 1069547010 22 62 (-368924143120184) (-237624103021443) = ((131444904342609), (368717404780327), 4194302, 2097152) := by decide +kernel
theorem c256 : cstats 4194302 1073741312 22 62 (131444904342609) (368717404780327) = ((207168148382208), (-244796984986112), 4194302, 2097150) := by decide +kernel
theorem c257 : cstats 4194302 1077935614 22 62 (207168148382208) (-244796984986112) = ((-542851100306632), (-63053903179499), 4194302, 2097151) := by decide +kernel
theorem c258 : cstats 4194302 1082129916 22 62 (-542851100306632) (-63053903179499) = ((464382346964483), (542578888883415), 4194302, 2097152) := by decide +kernel
theorem c259 : cstats 4194302 1086324218 22 62 (464382346964483) (542578888883415) = ((84903721214468), (-372518256183810), 4194302, 2097150) := by decide +kernel
theorem c260 : cstats 4194302 1090518520 22 62 (84903721214468) (-372518256183810) = ((-406769616547008), (-104089383876343), 4194302, 2097151) := by decide +kernel
theorem c261 : cstats 4194302 1094712822 22 62 (-406769616547008) (-104089383876343) = ((294184318969345), (406319558245591), 4194302, 2097152) := by decide +kernel
theorem c262 : cstats 4194302 1098907124 22 62 (294184318969345) (406319558245591) = ((150793456231924), (-285644774771200), 4194302, 2097150) := by decide +kernel
theorem c263 : cstats 4194302 1103101426 22 62 (150793456231924) (-285644774771200) = ((-367846735473856), (-34378730192639), 4194302, 2097151) := by decide +kernel
theorem c264 : cstats 4194302 1107295728 22 62 (-367846735473856) (-34378730192639) = ((306355836853763), (334794830332119), 4194302, 2097152) := by decide +kernel
theorem c265 : cstats 4194302 1111490030 22 62 (306355836853763) (334794830332119) = ((471601554888), (-315694496678386), 4194302, 2097152) := by decide +kernel
theorem c266 : cstats 3461050 1115684332 22 62 (471601554888) (-315694496678386) = ((322831277612563), (322832402612607), 3461050, 1730527) := by decide +kernel
end DottyXor
namespace DottyXor
open OeisA182510
def stateCert (s : ℕ) (u v : ℤ) (nz neg : ℕ) : Prop :=
  a s=u ∧ a (s+1)=v ∧ nc 0 s=nz ∧ mc 0 s=neg
theorem baseCert : stateCert 0 0 1 0 0 := by simp [stateCert,a,nc,mc]
theorem extendCert (s n : ℕ) (u v u' v' : ℤ) (nz neg nz' neg' : ℕ)
    (h : stateCert s u v nz neg) (hc : cstats n s 22 62 u v = (u',v',nz',neg'))
    (hs : s+n+2 < 2^31) (hn : n+2 ≤ 2^22) :
    stateCert (s+n) u' v' (nz+nz') (neg+neg') := by
  have hr : ∀ i< n+2, -(2:ℤ)^62 ≤ a (s+i) ∧ a (s+i)<(2:ℤ)^62 := by
    intro i hi
    have hh := bound_a (s+i) (by omega)
    have hh' : (↑(s+i):ℤ) < 2147483647 := by
      have : s+i < 2147483647 := by omega
      exact_mod_cast this
    norm_num at hh ⊢
    omega
  have e := cstats_correct n s 22 62 hn hr
  rcases h with ⟨h0,h1,h2,h3⟩
  rw [h0,h1,hc] at e
  simp only [Prod.mk.injEq] at e
  rcases e with ⟨e0,e1,e2,e3⟩
  refine ⟨e0.symm,?_,?_,?_⟩
  · exact e1.symm
  · simp only [nc,Finset.sum_range_add,Nat.zero_add] at h2 e2 ⊢
    rw [h2,← e2]
  · simp only [mc,Finset.sum_range_add,Nat.zero_add] at h3 e3 ⊢
    rw [h3,← e3]
theorem r0 : stateCert 4194302 (-6529174605) (-15822021321) 4194294 2097120 :=
  extendCert 0 4194302 (0) (1) (-6529174605) (-15822021321) 0 0 4194294 2097120 baseCert c0 (by decide) (by decide)
theorem r1 : stateCert 8388604 (-36278335192) (-90166332418) 8388596 4194268 :=
  extendCert 4194302 4194302 (-6529174605) (-15822021321) (-36278335192) (-90166332418) 4194294 2097120 4194302 2097148 r0 c1 (by decide) (by decide)
theorem r2 : stateCert 12582906 (-90966065152) (77917585405) 12582898 6291417 :=
  extendCert 8388604 4194302 (-36278335192) (-90166332418) (-90966065152) (77917585405) 8388596 4194268 4194302 2097149 r1 c2 (by decide) (by decide)
theorem r3 : stateCert 16777208 (184278102961) (55112047935) 16777200 8388568 :=
  extendCert 12582906 4194302 (-90966065152) (77917585405) (184278102961) (55112047935) 12582898 6291417 4194302 2097151 r2 c3 (by decide) (by decide)
theorem r4 : stateCert 20971510 (560776644896) (83310081024) 20971502 10485706 :=
  extendCert 16777208 4194302 (184278102961) (55112047935) (560776644896) (83310081024) 16777200 8388568 4194302 2097138 r3 c4 (by decide) (by decide)
theorem r5 : stateCert 25165812 (-593057808384) (-533674852363) 25165804 12582879 :=
  extendCert 20971510 4194302 (560776644896) (83310081024) (-593057808384) (-533674852363) 20971502 10485706 4194302 2097173 r4 c5 (by decide) (by decide)
theorem r6 : stateCert 29360114 (112203183027) (600472231231) 29360106 14680031 :=
  extendCert 25165812 4194302 (-593057808384) (-533674852363) (112203183027) (600472231231) 25165804 12582879 4194302 2097152 r5 c6 (by decide) (by decide)
theorem r7 : stateCert 33554416 (458037168420) (-240808954882) 33554408 16777181 :=
  extendCert 29360114 4194302 (112203183027) (600472231231) (458037168420) (-240808954882) 29360106 14680031 4194302 2097150 r6 c7 (by decide) (by decide)
theorem r8 : stateCert 37748718 (523365253144) (-363331584023) 37748710 18874320 :=
  extendCert 33554416 4194302 (458037168420) (-240808954882) (523365253144) (-363331584023) 33554408 16777181 4194302 2097139 r7 c8 (by decide) (by decide)
theorem r9 : stateCert 41943020 (-662988082223) (154449943871) 41943012 20971477 :=
  extendCert 37748718 4194302 (523365253144) (-363331584023) (-662988082223) (154449943871) 37748710 18874320 4194302 2097157 r8 c9 (by decide) (by decide)
theorem r10 : stateCert 46137322 (933776099572) (425900831744) 46137314 23068628 :=
  extendCert 41943020 4194302 (-662988082223) (154449943871) (933776099572) (425900831744) 41943012 20971477 4194302 2097151 r9 c10 (by decide) (by decide)
theorem r11 : stateCert 50331624 (-1144558452744) (-1083422277695) 50331616 25165777 :=
  extendCert 46137322 4194302 (933776099572) (425900831744) (-1144558452744) (-1083422277695) 46137314 23068628 4194302 2097149 r10 c11 (by decide) (by decide)
theorem r12 : stateCert 54525926 (-84190907437) (1205609635135) 54525918 27262929 :=
  extendCert 50331624 4194302 (-1144558452744) (-1083422277695) (-84190907437) (1205609635135) 50331616 25165777 4194302 2097152 r11 c12 (by decide) (by decide)
theorem r13 : stateCert 58720228 (886552430840) (106781406206) 58720220 29360078 :=
  extendCert 54525926 4194302 (-84190907437) (1205609635135) (886552430840) (106781406206) 54525918 27262929 4194302 2097149 r12 c13 (by decide) (by decide)
theorem r14 : stateCert 62914530 (-778043392024) (-917776629827) 62914522 31457228 :=
  extendCert 58720228 4194302 (886552430840) (106781406206) (-778043392024) (-917776629827) 58720220 29360078 4194302 2097150 r13 c14 (by decide) (by decide)
theorem r15 : stateCert 67108832 (-104575224943) (731519065415) 67108824 33554380 :=
  extendCert 62914530 4194302 (-778043392024) (-917776629827) (-104575224943) (731519065415) 62914522 31457228 4194302 2097152 r14 c15 (by decide) (by decide)
theorem r16 : stateCert 71303134 (-954558281536) (-2393191549952) 71303126 35651532 :=
  extendCert 67108832 4194302 (-104575224943) (731519065415) (-954558281536) (-2393191549952) 67108824 33554380 4194302 2097152 r15 c16 (by decide) (by decide)
theorem r17 : stateCert 75497436 (-2294015852648) (878748630997) 75497428 37748684 :=
  extendCert 71303134 4194302 (-954558281536) (-2393191549952) (-2294015852648) (878748630997) 71303126 35651532 4194302 2097152 r16 c17 (by decide) (by decide)
theorem r18 : stateCert 79691738 (2725304906691) (2477691706679) 79691730 39845835 :=
  extendCert 75497436 4194302 (-2294015852648) (878748630997) (2725304906691) (2477691706679) 75497428 37748684 4194302 2097151 r17 c18 (by decide) (by decide)
theorem r19 : stateCert 83886040 (-166830241596) (-3315619662850) 83886032 41942985 :=
  extendCert 79691738 4194302 (2725304906691) (2477691706679) (-166830241596) (-3315619662850) 79691730 39845835 4194302 2097150 r18 c19 (by decide) (by decide)
theorem r20 : stateCert 88080342 (-3089490772192) (-138734993335) 88080334 44040151 :=
  extendCert 83886040 4194302 (-166830241596) (-3315619662850) (-3089490772192) (-138734993335) 83886032 41942985 4194302 2097166 r19 c20 (by decide) (by decide)
theorem r21 : stateCert 92274644 (2757903037377) (2242793905591) 92274636 46137311 :=
  extendCert 88080342 4194302 (-3089490772192) (-138734993335) (2757903037377) (2242793905591) 88080334 44040151 4194302 2097160 r20 c21 (by decide) (by decide)
theorem r22 : stateCert 96468946 (-1089203828620) (-4769482869760) 96468938 48234461 :=
  extendCert 92274644 4194302 (2757903037377) (2242793905591) (-1089203828620) (-4769482869760) 92274636 46137311 4194302 2097150 r21 c22 (by decide) (by decide)
theorem r23 : stateCert 100663248 (-3785174810976) (-851343048575) 100663240 50331613 :=
  extendCert 96468946 4194302 (-1089203828620) (-4769482869760) (-3785174810976) (-851343048575) 96468938 48234461 4194302 2097152 r22 c23 (by decide) (by decide)
theorem r24 : stateCert 104857550 (1664414430147) (4169388727735) 104857542 52428765 :=
  extendCert 100663248 4194302 (-3785174810976) (-851343048575) (1664414430147) (4169388727735) 100663240 50331613 4194302 2097152 r23 c24 (by decide) (by decide)
theorem r25 : stateCert 109051852 (2913558890440) (-502684519410) 109051844 54525915 :=
  extendCert 104857550 4194302 (1664414430147) (4169388727735) (2913558890440) (-502684519410) 104857542 52428765 4194302 2097150 r24 c25 (by decide) (by decide)
theorem r26 : stateCert 113246154 (-3614634410336) (-2671415132035) 113246146 56623066 :=
  extendCert 109051852 4194302 (2913558890440) (-502684519410) (-3614634410336) (-2671415132035) 109051844 54525915 4194302 2097151 r25 c26 (by decide) (by decide)
theorem r27 : stateCert 117440456 (725645308865) (3285028118079) 117440448 58720218 :=
  extendCert 113246154 4194302 (-3614634410336) (-2671415132035) (725645308865) (3285028118079) 113246146 56623066 4194302 2097152 r26 c27 (by decide) (by decide)
theorem r28 : stateCert 121634758 (3697176512448) (618436162704) 121634750 60817367 :=
  extendCert 117440456 4194302 (725645308865) (3285028118079) (3697176512448) (618436162704) 117440448 58720218 4194302 2097149 r27 c28 (by decide) (by decide)
theorem r29 : stateCert 125829060 (-2538308895072) (-3103944343435) 125829052 62914517 :=
  extendCert 121634758 4194302 (3697176512448) (618436162704) (-2538308895072) (-3103944343435) 121634750 60817367 4194302 2097150 r28 c29 (by decide) (by decide)
theorem r30 : stateCert 130023362 (-311991946301) (2865899707967) 130023354 65011669 :=
  extendCert 125829060 4194302 (-2538308895072) (-3103944343435) (-311991946301) (2865899707967) 125829052 62914517 4194302 2097152 r29 c30 (by decide) (by decide)
theorem r31 : stateCert 134217664 (3268757718980) (128289797262) 134217656 67108820 :=
  extendCert 130023362 4194302 (-311991946301) (2865899707967) (3268757718980) (128289797262) 130023354 65011669 4194302 2097151 r30 c31 (by decide) (by decide)
theorem r32 : stateCert 138411966 (-14681456509288) (-5828073488279) 138411958 69205971 :=
  extendCert 134217664 4194302 (3268757718980) (128289797262) (-14681456509288) (-5828073488279) 134217656 67108820 4194302 2097151 r31 c32 (by decide) (by decide)
theorem r33 : stateCert 142606268 (9614667330369) (15551538601663) 142606260 71303123 :=
  extendCert 138411966 4194302 (-14681456509288) (-5828073488279) (9614667330369) (15551538601663) 138411958 69205971 4194302 2097152 r32 c33 (by decide) (by decide)
theorem r34 : stateCert 146800570 (6481129015252) (-10377753856784) 146800562 73400273 :=
  extendCert 142606268 4194302 (9614667330369) (15551538601663) (6481129015252) (-10377753856784) 142606260 71303123 4194302 2097150 r33 c34 (by decide) (by decide)
theorem r35 : stateCert 150994872 (-16463800828136) (-5372752428831) 150994864 75497424 :=
  extendCert 146800570 4194302 (6481129015252) (-10377753856784) (-16463800828136) (-5372752428831) 146800562 73400273 4194302 2097151 r34 c35 (by decide) (by decide)
theorem r36 : stateCert 155189174 (13609104356163) (18180763229887) 155189166 77594576 :=
  extendCert 150994872 4194302 (-16463800828136) (-5372752428831) (13609104356163) (18180763229887) 150994864 75497424 4194302 2097152 r35 c36 (by decide) (by decide)
theorem r37 : stateCert 159383476 (6617649416280) (-12598805597074) 159383468 79691726 :=
  extendCert 155189174 4194302 (13609104356163) (18180763229887) (6617649416280) (-12598805597074) 155189166 77594576 4194302 2097150 r36 c37 (by decide) (by decide)
theorem r38 : stateCert 163577778 (-18788183441624) (-6563024600611) 163577770 81788877 :=
  extendCert 159383476 4194302 (6617649416280) (-12598805597074) (-18788183441624) (-6563024600611) 159383468 79691726 4194302 2097151 r37 c38 (by decide) (by decide)
theorem r39 : stateCert 167772080 (16120938804289) (23555948355015) 167772072 83886029 :=
  extendCert 163577778 4194302 (-18788183441624) (-6563024600611) (16120938804289) (23555948355015) 163577770 81788877 4194302 2097152 r38 c39 (by decide) (by decide)
theorem r40 : stateCert 171966382 (6607469840576) (-16506454084624) 171966374 85983179 :=
  extendCert 167772080 4194302 (16120938804289) (23555948355015) (6607469840576) (-16506454084624) 167772072 83886029 4194302 2097150 r39 c40 (by decide) (by decide)
theorem r41 : stateCert 176160684 (-22030967636040) (-6843199913387) 176160676 88080330 :=
  extendCert 171966382 4194302 (6607469840576) (-16506454084624) (-22030967636040) (-6843199913387) 171966374 85983179 4194302 2097151 r40 c41 (by decide) (by decide)
theorem r42 : stateCert 180354986 (15247818929523) (22182900997335) 180354978 90177482 :=
  extendCert 176160684 4194302 (-22030967636040) (-6843199913387) (15247818929523) (22182900997335) 176160676 88080330 4194302 2097152 r41 c42 (by decide) (by decide)
theorem r43 : stateCert 184549288 (2956013635780) (-17219032779794) 184549280 92274632 :=
  extendCert 180354986 4194302 (15247818929523) (22182900997335) (2956013635780) (-17219032779794) 180354978 90177482 4194302 2097150 r42 c43 (by decide) (by decide)
theorem r44 : stateCert 188743590 (-18970199458080) (-1134060109175) 188743582 94371783 :=
  extendCert 184549288 4194302 (2956013635780) (-17219032779794) (-18970199458080) (-1134060109175) 184549280 92274632 4194302 2097151 r43 c44 (by decide) (by decide)
theorem r45 : stateCert 192937892 (17033703241137) (17510161128471) 192937884 96468935 :=
  extendCert 188743590 4194302 (-18970199458080) (-1134060109175) (17033703241137) (17510161128471) 188743582 94371783 4194302 2097152 r44 c45 (by decide) (by decide)
theorem r46 : stateCert 197132194 (1717557299412) (-15079753190416) 197132186 98566087 :=
  extendCert 192937892 4194302 (17033703241137) (17510161128471) (1717557299412) (-15079753190416) 192937884 96468935 4194302 2097152 r45 c46 (by decide) (by decide)
theorem r47 : stateCert 201326496 (-25574852526496) (-6928319118847) 201326488 100663237 :=
  extendCert 197132194 4194302 (1717557299412) (-15079753190416) (-25574852526496) (-6928319118847) 197132186 98566087 4194302 2097150 r46 c47 (by decide) (by decide)
theorem r48 : stateCert 205520798 (23037983634739) (29583146425495) 205520790 102760389 :=
  extendCert 201326496 4194302 (-25574852526496) (-6928319118847) (23037983634739) (29583146425495) 201326488 100663237 4194302 2097152 r47 c48 (by decide) (by decide)
theorem r49 : stateCert 209715100 (5465440553320) (-23331308113026) 209715092 104857539 :=
  extendCert 205520798 4194302 (23037983634739) (29583146425495) (5465440553320) (-23331308113026) 205520790 102760389 4194302 2097150 r48 c49 (by decide) (by decide)
theorem r50 : stateCert 213909402 (-27997474128352) (-4392681995779) 213909394 106954690 :=
  extendCert 209715100 4194302 (5465440553320) (-23331308113026) (-27997474128352) (-4392681995779) 209715092 104857539 4194302 2097151 r49 c50 (by decide) (by decide)
theorem r51 : stateCert 218103704 (22670579381553) (26327628323999) 218103696 109051842 :=
  extendCert 213909402 4194302 (-27997474128352) (-4392681995779) (22670579381553) (26327628323999) 213909394 106954690 4194302 2097152 r50 c51 (by decide) (by decide)
theorem r52 : stateCert 222298006 (4486913624160) (-22953283882112) 222297998 111148992 :=
  extendCert 218103704 4194302 (22670579381553) (26327628323999) (4486913624160) (-22953283882112) 218103696 109051842 4194302 2097150 r51 c52 (by decide) (by decide)
theorem r53 : stateCert 226492308 (-26871714546144) (-3161154649611) 226492300 113246143 :=
  extendCert 222298006 4194302 (4486913624160) (-22953283882112) (-26871714546144) (-3161154649611) 222297998 111148992 4194302 2097151 r52 c53 (by decide) (by decide)
theorem r54 : stateCert 230686610 (23495615755763) (27280876182431) 230686602 115343295 :=
  extendCert 226492308 4194302 (-26871714546144) (-3161154649611) (23495615755763) (27280876182431) 226492300 113246143 4194302 2097152 r53 c54 (by decide) (by decide)
theorem r55 : stateCert 234880912 (4009035597924) (-24282693700738) 234880904 117440445 :=
  extendCert 230686610 4194302 (23495615755763) (27280876182431) (4009035597924) (-24282693700738) 230686602 115343295 4194302 2097150 r54 c55 (by decide) (by decide)
theorem r56 : stateCert 239075214 (-26557385015752) (-4082949422615) 239075206 119537596 :=
  extendCert 234880912 4194302 (4009035597924) (-24282693700738) (-26557385015752) (-4082949422615) 234880904 117440445 4194302 2097151 r55 c56 (by decide) (by decide)
theorem r57 : stateCert 243269516 (21928137242065) (27075372063647) 243269508 121634748 :=
  extendCert 239075214 4194302 (-26557385015752) (-4082949422615) (21928137242065) (27075372063647) 239075206 119537596 4194302 2097152 r56 c57 (by decide) (by decide)
theorem r58 : stateCert 247463818 (5362155816820) (-21856657935488) 247463810 123731898 :=
  extendCert 243269516 4194302 (21928137242065) (27075372063647) (5362155816820) (-21856657935488) 243269508 121634748 4194302 2097150 r57 c58 (by decide) (by decide)
theorem r59 : stateCert 251658120 (-28307340919464) (-5966665874943) 251658112 125829049 :=
  extendCert 247463818 4194302 (5362155816820) (-21856657935488) (-28307340919464) (-5966665874943) 247463810 123731898 4194302 2097151 r58 c59 (by decide) (by decide)
theorem r60 : stateCert 255852422 (22523577415123) (28313362832287) 255852414 127926201 :=
  extendCert 251658120 4194302 (-28307340919464) (-5966665874943) (22523577415123) (28313362832287) 251658112 125829049 4194302 2097152 r59 c60 (by decide) (by decide)
theorem r61 : stateCert 260046724 (5398549792632) (-22770764549250) 260046716 130023351 :=
  extendCert 255852422 4194302 (22523577415123) (28313362832287) (5398549792632) (-22770764549250) 255852414 127926201 4194302 2097150 r60 c61 (by decide) (by decide)
theorem r62 : stateCert 264241026 (-27866720895672) (-5137212898819) 264241018 132120502 :=
  extendCert 260046724 4194302 (5398549792632) (-22770764549250) (-27866720895672) (-5137212898819) 260046716 130023351 4194302 2097151 r61 c62 (by decide) (by decide)
theorem r63 : stateCert 268435328 (22886921582033) (27553120066471) 268435320 134217654 :=
  extendCert 264241026 4194302 (-27866720895672) (-5137212898819) (22886921582033) (27553120066471) 264241018 132120502 4194302 2097152 r62 c63 (by decide) (by decide)
theorem r64 : stateCert 272629630 (6008254793344) (-41686370946176) 272629622 136314804 :=
  extendCert 268435328 4194302 (22886921582033) (27553120066471) (6008254793344) (-41686370946176) 268435320 134217654 4194302 2097150 r63 c64 (by decide) (by decide)
theorem r65 : stateCert 276823932 (-35219235144264) (2325951283605) 276823924 138411957 :=
  extendCert 272629630 4194302 (6008254793344) (-41686370946176) (-35219235144264) (2325951283605) 272629622 136314804 4194302 2097153 r64 c65 (by decide) (by decide)
theorem r66 : stateCert 281018234 (43148597572739) (31257126706263) 281018226 140509108 :=
  extendCert 276823932 4194302 (-35219235144264) (2325951283605) (43148597572739) (31257126706263) 276823924 138411957 4194302 2097151 r65 c66 (by decide) (by decide)
theorem r67 : stateCert 285212536 (-25041804425596) (-59154221042818) 285212528 142606258 :=
  extendCert 281018234 4194302 (43148597572739) (31257126706263) (-25041804425596) (-59154221042818) 281018226 140509108 4194302 2097150 r66 c67 (by decide) (by decide)
theorem r68 : stateCert 289406838 (-38303835357248) (29184248250249) 289406830 144703410 :=
  extendCert 285212536 4194302 (-25041804425596) (-59154221042818) (-38303835357248) (29184248250249) 285212528 142606258 4194302 2097152 r67 c68 (by decide) (by decide)
theorem r69 : stateCert 293601140 (68135895216769) (41255391140951) 293601132 146800561 :=
  extendCert 289406838 4194302 (-38303835357248) (29184248250249) (68135895216769) (41255391140951) 289406830 144703410 4194302 2097151 r68 c69 (by decide) (by decide)
theorem r70 : stateCert 297795442 (-28516328110220) (-72881221733504) 297795434 148897711 :=
  extendCert 293601140 4194302 (68135895216769) (41255391140951) (-28516328110220) (-72881221733504) 293601132 146800561 4194302 2097150 r69 c70 (by decide) (by decide)
theorem r71 : stateCert 301989744 (-48174467120704) (10265575816577) 301989736 150994863 :=
  extendCert 297795442 4194302 (-28516328110220) (-72881221733504) (-48174467120704) (10265575816577) 297795434 148897711 4194302 2097152 r70 c71 (by decide) (by decide)
theorem r72 : stateCert 306184046 (58153971789955) (55424387587415) 306184038 153092014 :=
  extendCert 301989744 4194302 (-48174467120704) (10265575816577) (58153971789955) (55424387587415) 301989736 150994863 4194302 2097151 r71 c72 (by decide) (by decide)
theorem r73 : stateCert 310378348 (-3524597086392) (-59883560176242) 310378340 155189164 :=
  extendCert 306184046 4194302 (58153971789955) (55424387587415) (-3524597086392) (-59883560176242) 306184038 153092014 4194302 2097150 r72 c73 (by decide) (by decide)
theorem r74 : stateCert 314572650 (-51541377547584) (4325279529853) 314572642 157286316 :=
  extendCert 310378348 4194302 (-3524597086392) (-59883560176242) (-51541377547584) (4325279529853) 310378340 155189164 4194302 2097152 r73 c74 (by decide) (by decide)
theorem r75 : stateCert 318766952 (54397167251585) (46323083451551) 318766944 159383467 :=
  extendCert 314572650 4194302 (-51541377547584) (4325279529853) (54397167251585) (46323083451551) 314572642 157286316 4194302 2097151 r74 c75 (by decide) (by decide)
theorem r76 : stateCert 322961254 (-6444583450560) (-54065624320304) 322961246 161480617 :=
  extendCert 318766952 4194302 (54397167251585) (46323083451551) (-6444583450560) (-54065624320304) 318766944 159383467 4194302 2097150 r75 c76 (by decide) (by decide)
theorem r77 : stateCert 327155556 (-50423553588288) (5095836088693) 327155548 163577769 :=
  extendCert 322961254 4194302 (-6444583450560) (-54065624320304) (-50423553588288) (5095836088693) 322961246 161480617 4194302 2097152 r76 c77 (by decide) (by decide)
theorem r78 : stateCert 331349858 (57454244442755) (52417272945567) 331349850 165674920 :=
  extendCert 327155556 4194302 (-50423553588288) (5095836088693) (57454244442755) (52417272945567) 327155548 163577769 4194302 2097151 r77 c78 (by decide) (by decide)
theorem r79 : stateCert 335544160 (-15131553265084) (-57008197011762) 335544152 167772070 :=
  extendCert 331349858 4194302 (57454244442755) (52417272945567) (-15131553265084) (-57008197011762) 331349850 165674920 4194302 2097150 r78 c79 (by decide) (by decide)
theorem r80 : stateCert 339738462 (-45715187300936) (10754434529193) 339738454 169869222 :=
  extendCert 335544160 4194302 (-15131553265084) (-57008197011762) (-45715187300936) (10754434529193) 335544152 167772070 4194302 2097152 r79 c80 (by decide) (by decide)
theorem r81 : stateCert 343932764 (54542306948225) (47695946258847) 343932756 171966373 :=
  extendCert 339738462 4194302 (-45715187300936) (10754434529193) (54542306948225) (47695946258847) 339738454 169869222 4194302 2097151 r80 c81 (by decide) (by decide)
theorem r82 : stateCert 348127066 (-8491932283756) (-54900190152976) 348127058 174063523 :=
  extendCert 343932764 4194302 (54542306948225) (47695946258847) (-8491932283756) (-54900190152976) 343932756 171966373 4194302 2097150 r81 c82 (by decide) (by decide)
theorem r83 : stateCert 352321368 (-46197020555528) (14085227804001) 352321360 176160675 :=
  extendCert 348127066 4194302 (-8491932283756) (-54900190152976) (-46197020555528) (14085227804001) 348127058 174063523 4194302 2097152 r82 c83 (by decide) (by decide)
theorem r84 : stateCert 356515670 (60733485528707) (45739085338783) 356515662 178257826 :=
  extendCert 352321368 4194302 (-46197020555528) (14085227804001) (60733485528707) (45739085338783) 352321360 176160675 4194302 2097151 r83 c84 (by decide) (by decide)
theorem r85 : stateCert 360709972 (-12561124389928) (-58483014961362) 360709964 180354976 :=
  extendCert 356515670 4194302 (60733485528707) (45739085338783) (-12561124389928) (-58483014961362) 356515662 178257826 4194302 2097150 r84 c85 (by decide) (by decide)
theorem r86 : stateCert 364904274 (-44259008837560) (13414856389597) 364904266 182452128 :=
  extendCert 360709972 4194302 (-12561124389928) (-58483014961362) (-44259008837560) (13414856389597) 360709964 180354976 4194302 2097152 r85 c86 (by decide) (by decide)
theorem r87 : stateCert 369098576 (65043434878593) (44673967003687) 369098568 184549279 :=
  extendCert 364904274 4194302 (-44259008837560) (13414856389597) (65043434878593) (44673967003687) 364904266 182452128 4194302 2097151 r86 c87 (by decide) (by decide)
theorem r88 : stateCert 373292878 (-34492817044480) (-77420096194960) 373292870 186646429 :=
  extendCert 369098576 4194302 (65043434878593) (44673967003687) (-34492817044480) (-77420096194960) 369098568 184549279 4194302 2097150 r87 c88 (by decide) (by decide)
theorem r89 : stateCert 377487180 (-43918674622120) (35697662620629) 377487172 188743581 :=
  extendCert 373292878 4194302 (-34492817044480) (-77420096194960) (-43918674622120) (35697662620629) 373292870 186646429 4194302 2097152 r88 c89 (by decide) (by decide)
theorem r90 : stateCert 381681482 (79726552331763) (45629731444599) 381681474 190840732 :=
  extendCert 377487180 4194302 (-43918674622120) (35697662620629) (79726552331763) (45629731444599) 377487172 188743581 4194302 2097151 r89 c90 (by decide) (by decide)
theorem r91 : stateCert 385875784 (-30516277113852) (-76093102295442) 385875776 192937882 :=
  extendCert 381681482 4194302 (79726552331763) (45629731444599) (-30516277113852) (-76093102295442) 381681474 190840732 4194302 2097150 r90 c91 (by decide) (by decide)
theorem r92 : stateCert 390070086 (-39169237710144) (30944522138185) 390070078 195035034 :=
  extendCert 385875784 4194302 (-30516277113852) (-76093102295442) (-39169237710144) (30944522138185) 385875776 192937882 4194302 2097152 r91 c92 (by decide) (by decide)
theorem r93 : stateCert 394264388 (72740502812529) (39748226717175) 394264380 197132185 :=
  extendCert 390070086 4194302 (-39169237710144) (30944522138185) (72740502812529) (39748226717175) 390070078 195035034 4194302 2097151 r92 c93 (by decide) (by decide)
theorem r94 : stateCert 398458690 (-31795669857260) (-76807425821072) 398458682 199229335 :=
  extendCert 394264388 4194302 (72740502812529) (39748226717175) (-31795669857260) (-76807425821072) 394264380 197132185 4194302 2097150 r93 c94 (by decide) (by decide)
theorem r95 : stateCert 402652992 (-32869250495552) (58052522799169) 402652984 201326487 :=
  extendCert 398458690 4194302 (-31795669857260) (-76807425821072) (-32869250495552) (58052522799169) 398458682 199229335 4194302 2097152 r94 c95 (by decide) (by decide)
theorem r96 : stateCert 406847294 (92354460825715) (36879691879927) 406847286 203423638 :=
  extendCert 402652992 4194302 (-32869250495552) (58052522799169) (92354460825715) (36879691879927) 402652984 201326487 4194302 2097151 r95 c96 (by decide) (by decide)
theorem r97 : stateCert 411041596 (-49055679607832) (-85545654225346) 411041588 205520788 :=
  extendCert 406847294 4194302 (92354460825715) (36879691879927) (-49055679607832) (-85545654225346) 406847286 203423638 4194302 2097150 r96 c97 (by decide) (by decide)
theorem r98 : stateCert 415235898 (-39710051267648) (44526844506301) 415235890 207617940 :=
  extendCert 411041596 4194302 (-49055679607832) (-85545654225346) (-39710051267648) (44526844506301) 411041588 205520788 4194302 2097152 r97 c98 (by decide) (by decide)
theorem r99 : stateCert 419430200 (75596521847409) (29175392966143) 419430192 209715091 :=
  extendCert 415235898 4194302 (-39710051267648) (44526844506301) (75596521847409) (29175392966143) 415235890 207617940 4194302 2097151 r98 c99 (by decide) (by decide)
theorem r100 : stateCert 423624502 (-48406816584736) (-76450456996288) 423624494 211812241 :=
  extendCert 419430200 4194302 (75596521847409) (29175392966143) (-48406816584736) (-76450456996288) 419430192 209715091 4194302 2097150 r99 c100 (by decide) (by decide)
theorem r101 : stateCert 427818804 (-27719047836736) (48976174772405) 427818796 213909393 :=
  extendCert 423624502 4194302 (-48406816584736) (-76450456996288) (-27719047836736) (48976174772405) 423624494 211812241 4194302 2097152 r100 c101 (by decide) (by decide)
theorem r102 : stateCert 432013106 (76858571143667) (29312731256319) 432013098 216006544 :=
  extendCert 427818804 4194302 (-27719047836736) (48976174772405) (76858571143667) (29312731256319) 427818796 213909393 4194302 2097151 r101 c102 (by decide) (by decide)
theorem r103 : stateCert 436207408 (-54363864921244) (-81799150897602) 436207400 218103694 :=
  extendCert 432013106 4194302 (76858571143667) (29312731256319) (-54363864921244) (-81799150897602) 432013098 216006544 4194302 2097150 r102 c103 (by decide) (by decide)
theorem r104 : stateCert 440401710 (-31226618442792) (56191564640425) 440401702 220200846 :=
  extendCert 436207408 4194302 (-54363864921244) (-81799150897602) (-31226618442792) (56191564640425) 436207400 218103694 4194302 2097152 r103 c104 (by decide) (by decide)
theorem r105 : stateCert 444596012 (88433826773393) (34938718983679) 444596004 222297997 :=
  extendCert 440401710 4194302 (-31226618442792) (56191564640425) (88433826773393) (34938718983679) 440401702 220200846 4194302 2097151 r104 c105 (by decide) (by decide)
theorem r106 : stateCert 448790314 (-51288865469132) (-87053858835392) 448790306 224395147 :=
  extendCert 444596012 4194302 (88433826773393) (34938718983679) (-51288865469132) (-87053858835392) 444596004 222297997 4194302 2097150 r105 c106 (by decide) (by decide)
theorem r107 : stateCert 452984616 (-36430097151048) (52299900645505) 452984608 226492299 :=
  extendCert 448790314 4194302 (-51288865469132) (-87053858835392) (-36430097151048) (52299900645505) 448790306 224395147 4194302 2097152 r106 c107 (by decide) (by decide)
theorem r108 : stateCert 457178918 (89108455405971) (35907200554495) 457178910 228589450 :=
  extendCert 452984616 4194302 (-36430097151048) (52299900645505) (89108455405971) (35907200554495) 452984608 226492299 4194302 2097151 r107 c108 (by decide) (by decide)
theorem r109 : stateCert 461373220 (-56381065098056) (-90842774964674) 461373212 230686600 :=
  extendCert 457178918 4194302 (89108455405971) (35907200554495) (-56381065098056) (-90842774964674) 457178910 228589450 4194302 2097150 r108 c109 (by decide) (by decide)
theorem r110 : stateCert 465567522 (-34958559146712) (54213019168381) 465567514 232783752 :=
  extendCert 461373220 4194302 (-56381065098056) (-90842774964674) (-34958559146712) (54213019168381) 461373212 230686600 4194302 2097152 r109 c110 (by decide) (by decide)
theorem r111 : stateCert 469761824 (90856255436753) (33194089846279) 469761816 234880903 :=
  extendCert 465567522 4194302 (-34958559146712) (54213019168381) (90856255436753) (33194089846279) 465567514 232783752 4194302 2097151 r110 c111 (by decide) (by decide)
theorem r112 : stateCert 473956126 (-59431745975168) (-85165935495616) 473956118 236978053 :=
  extendCert 469761824 4194302 (90856255436753) (33194089846279) (-59431745975168) (-85165935495616) 469761816 234880903 4194302 2097150 r111 c112 (by decide) (by decide)
theorem r113 : stateCert 478150428 (-24803620680488) (61325262712981) 478150420 239075205 :=
  extendCert 473956126 4194302 (-59431745975168) (-85165935495616) (-24803620680488) (61325262712981) 473956118 236978053 4194302 2097152 r112 c113 (by decide) (by decide)
theorem r114 : stateCert 482344730 (86730167597059) (25389865833975) 482344722 241172356 :=
  extendCert 478150428 4194302 (-24803620680488) (61325262712981) (86730167597059) (25389865833975) 478150420 239075205 4194302 2097151 r113 c114 (by decide) (by decide)
theorem r115 : stateCert 486539032 (-65362688963452) (-91462173002178) 486539024 243269506 :=
  extendCert 482344730 4194302 (86730167597059) (25389865833975) (-65362688963452) (-91462173002178) 482344722 241172356 4194302 2097150 r114 c115 (by decide) (by decide)
theorem r116 : stateCert 490733334 (-23991595037472) (66374244233353) 490733326 245366658 :=
  extendCert 486539032 4194302 (-65362688963452) (-91462173002178) (-23991595037472) (66374244233353) 486539024 243269506 4194302 2097152 r115 c116 (by decide) (by decide)
theorem r117 : stateCert 494927636 (91292077176833) (23260887455735) 494927628 247463809 :=
  extendCert 490733334 4194302 (-23991595037472) (66374244233353) (91292077176833) (23260887455735) 490733326 245366658 4194302 2097151 r116 c117 (by decide) (by decide)
theorem r118 : stateCert 499121938 (-68023450563404) (-91651705211328) 499121930 249560959 :=
  extendCert 494927636 4194302 (91292077176833) (23260887455735) (-68023450563404) (-91651705211328) 494927628 247463809 4194302 2097150 r117 c118 (by decide) (by decide)
theorem r119 : stateCert 503316240 (-22691016864544) (67111212806209) 503316232 251658111 :=
  extendCert 499121938 4194302 (-68023450563404) (-91651705211328) (-22691016864544) (67111212806209) 499121930 249560959 4194302 2097152 r118 c119 (by decide) (by decide)
theorem r120 : stateCert 507510542 (86097700108291) (21505084692471) 507510534 253755262 :=
  extendCert 503316240 4194302 (-22691016864544) (67111212806209) (86097700108291) (21505084692471) 503316232 251658111 4194302 2097151 r119 c120 (by decide) (by decide)
theorem r121 : stateCert 511704844 (-62848698643320) (-85194473540018) 511704836 255852412 :=
  extendCert 507510542 4194302 (86097700108291) (21505084692471) (-62848698643320) (-85194473540018) 507510534 253755262 4194302 2097150 r120 c121 (by decide) (by decide)
theorem r122 : stateCert 515899146 (-22775901188896) (64161019064381) 515899138 257949564 :=
  extendCert 511704844 4194302 (-62848698643320) (-85194473540018) (-22775901188896) (64161019064381) 511704836 255852412 4194302 2097152 r121 c122 (by decide) (by decide)
theorem r123 : stateCert 520093448 (87186692421633) (22832095369727) 520093440 260046715 :=
  extendCert 515899146 4194302 (-22775901188896) (64161019064381) (87186692421633) (22832095369727) 515899138 257949564 4194302 2097151 r122 c123 (by decide) (by decide)
theorem r124 : stateCert 524287750 (-64381410571136) (-84821214038448) 524287742 262143865 :=
  extendCert 520093448 4194302 (87186692421633) (22832095369727) (-64381410571136) (-84821214038448) 520093440 260046715 4194302 2097150 r123 c124 (by decide) (by decide)
theorem r125 : stateCert 528482052 (-20253354488608) (64555094896693) 528482044 264241017 :=
  extendCert 524287750 4194302 (-64381410571136) (-84821214038448) (-20253354488608) (64555094896693) 524287742 262143865 4194302 2097152 r124 c125 (by decide) (by decide)
theorem r126 : stateCert 532676354 (84740305893379) (20315143870975) 532676346 266338168 :=
  extendCert 528482052 4194302 (-20253354488608) (64555094896693) (84740305893379) (20315143870975) 528482044 264241017 4194302 2097151 r125 c126 (by decide) (by decide)
theorem r127 : stateCert 536870656 (-63913254941564) (-84605106719154) 536870648 268435318 :=
  extendCert 532676354 4194302 (84740305893379) (20315143870975) (-63913254941564) (-84605106719154) 532676346 266338168 4194302 2097150 r126 c127 (by decide) (by decide)
theorem r128 : stateCert 541064958 (-151460973114152) (-30942718595031) 541064950 270532469 :=
  extendCert 536870656 4194302 (-63913254941564) (-84605106719154) (-151460973114152) (-30942718595031) 536870648 268435318 4194302 2097151 r127 c128 (by decide) (by decide)
theorem r129 : stateCert 545259260 (174137281918977) (210013296466943) 545259252 272629621 :=
  extendCert 541064958 4194302 (-151460973114152) (-30942718595031) (174137281918977) (210013296466943) 541064950 270532469 4194302 2097152 r128 c129 (by decide) (by decide)
theorem r130 : stateCert 549453562 (28943136886292) (-174911105861712) 549453554 274726771 :=
  extendCert 545259260 4194302 (174137281918977) (210013296466943) (28943136886292) (-174911105861712) 545259252 272629621 4194302 2097150 r129 c130 (by decide) (by decide)
theorem r131 : stateCert 553647864 (-217969472828712) (-22128728477151) 553647856 276823922 :=
  extendCert 549453562 4194302 (28943136886292) (-174911105861712) (-217969472828712) (-22128728477151) 549453554 274726771 4194302 2097151 r130 c131 (by decide) (by decide)
theorem r132 : stateCert 557842166 (211066601912323) (228524773284863) 557842158 278921074 :=
  extendCert 553647864 4194302 (-217969472828712) (-22128728477151) (211066601912323) (228524773284863) 553647856 276823922 4194302 2097152 r131 c132 (by decide) (by decide)
theorem r133 : stateCert 562036468 (10500165635608) (-218421288830034) 562036460 281018224 :=
  extendCert 557842166 4194302 (211066601912323) (228524773284863) (10500165635608) (-218421288830034) 557842158 278921074 4194302 2097150 r132 c133 (by decide) (by decide)
theorem r134 : stateCert 566230770 (-228185144816920) (-189184085475) 566230762 283115376 :=
  extendCert 562036468 4194302 (10500165635608) (-218421288830034) (-228185144816920) (-189184085475) 562036460 281018224 4194302 2097152 r133 c134 (by decide) (by decide)
theorem r135 : stateCert 570425072 (190913357068289) (226159622036487) 570425064 285212529 :=
  extendCert 566230770 4194302 (-228185144816920) (-189184085475) (190913357068289) (226159622036487) 566230762 283115376 4194302 2097153 r134 c135 (by decide) (by decide)
theorem r136 : stateCert 574619374 (41148536360448) (-186630779764816) 574619366 287309679 :=
  extendCert 570425072 4194302 (190913357068289) (226159622036487) (41148536360448) (-186630779764816) 570425064 285212529 4194302 2097150 r135 c136 (by decide) (by decide)
theorem r137 : stateCert 578813676 (-230940005627656) (-41633223543787) 578813668 289406830 :=
  extendCert 574619374 4194302 (41148536360448) (-186630779764816) (-230940005627656) (-41633223543787) 574619366 287309679 4194302 2097151 r136 c137 (by decide) (by decide)
theorem r138 : stateCert 583007978 (188418081732659) (226210087902231) 583007970 291503982 :=
  extendCert 578813676 4194302 (-230940005627656) (-41633223543787) (188418081732659) (226210087902231) 578813668 289406830 4194302 2097152 r137 c138 (by decide) (by decide)
theorem r139 : stateCert 587202280 (51075619261956) (-183681093533266) 587202272 293601132 :=
  extendCert 583007978 4194302 (188418081732659) (226210087902231) (51075619261956) (-183681093533266) 583007970 291503982 4194302 2097150 r138 c139 (by decide) (by decide)
theorem r140 : stateCert 591396582 (-230123953451744) (-49877098696247) 591396574 295698283 :=
  extendCert 587202280 4194302 (51075619261956) (-183681093533266) (-230123953451744) (-49877098696247) 587202272 293601132 4194302 2097151 r139 c140 (by decide) (by decide)
theorem r141 : stateCert 595590884 (171337516891249) (224059299142615) 595590876 297795435 :=
  extendCert 591396582 4194302 (-230123953451744) (-49877098696247) (171337516891249) (224059299142615) 591396574 295698283 4194302 2097152 r140 c141 (by decide) (by decide)
theorem r142 : stateCert 599785186 (49511013846548) (-187869642947664) 599785178 299892585 :=
  extendCert 595590884 4194302 (171337516891249) (224059299142615) (49511013846548) (-187869642947664) 595590876 297795435 4194302 2097150 r141 c142 (by decide) (by decide)
theorem r143 : stateCert 603979488 (-274453174939872) (-79680501715007) 603979480 301989736 :=
  extendCert 599785186 4194302 (49511013846548) (-187869642947664) (-274453174939872) (-79680501715007) 599785178 299892585 4194302 2097151 r142 c143 (by decide) (by decide)
theorem r144 : stateCert 608173790 (186859713249395) (272839222434775) 608173782 304086888 :=
  extendCert 603979488 4194302 (-274453174939872) (-79680501715007) (186859713249395) (272839222434775) 603979480 301989736 4194302 2097152 r143 c144 (by decide) (by decide)
theorem r145 : stateCert 612368092 (85139097161256) (-192939163973698) 612368084 306184038 :=
  extendCert 608173790 4194302 (186859713249395) (272839222434775) (85139097161256) (-192939163973698) 608173782 304086888 4194302 2097150 r144 c145 (by decide) (by decide)
theorem r146 : stateCert 616562394 (-271639291882656) (-75156445729859) 616562386 308281189 :=
  extendCert 612368092 4194302 (85139097161256) (-192939163973698) (-271639291882656) (-75156445729859) 612368084 306184038 4194302 2097151 r145 c146 (by decide) (by decide)
theorem r147 : stateCert 620756696 (190814388273777) (267643721293151) 620756688 310378341 :=
  extendCert 616562394 4194302 (-271639291882656) (-75156445729859) (190814388273777) (267643721293151) 616562386 308281189 4194302 2097152 r146 c147 (by decide) (by decide)
theorem r148 : stateCert 624950998 (72638783589792) (-192121979336256) 624950990 312475491 :=
  extendCert 620756696 4194302 (190814388273777) (267643721293151) (72638783589792) (-192121979336256) 620756688 310378341 4194302 2097150 r147 c148 (by decide) (by decide)
theorem r149 : stateCert 629145300 (-263334846786208) (-70717181793867) 629145292 314572642 :=
  extendCert 624950998 4194302 (72638783589792) (-192121979336256) (-263334846786208) (-70717181793867) 624950990 312475491 4194302 2097151 r148 c149 (by decide) (by decide)
theorem r150 : stateCert 633339602 (190988468666547) (264324550435039) 633339594 316669794 :=
  extendCert 629145300 4194302 (-263334846786208) (-70717181793867) (190988468666547) (264324550435039) 629145292 314572642 4194302 2097152 r149 c150 (by decide) (by decide)
theorem r151 : stateCert 637533904 (74461397421476) (-184818236454466) 637533896 318766944 :=
  extendCert 633339602 4194302 (190988468666547) (264324550435039) (74461397421476) (-184818236454466) 633339594 316669794 4194302 2097150 r150 c151 (by decide) (by decide)
theorem r152 : stateCert 641728206 (-253362662532616) (-87408116767447) 641728198 320864095 :=
  extendCert 637533904 4194302 (74461397421476) (-184818236454466) (-253362662532616) (-87408116767447) 637533896 318766944 4194302 2097151 r151 c152 (by decide) (by decide)
theorem r153 : stateCert 645922508 (167509677620497) (250390451790943) 645922500 322961247 :=
  extendCert 641728206 4194302 (-253362662532616) (-87408116767447) (167509677620497) (250390451790943) 641728198 320864095 4194302 2097152 r152 c153 (by decide) (by decide)
theorem r154 : stateCert 650116810 (82962953833780) (-172430292481600) 650116802 325058397 :=
  extendCert 645922508 4194302 (167509677620497) (250390451790943) (82962953833780) (-172430292481600) 645922500 322961247 4194302 2097150 r153 c154 (by decide) (by decide)
theorem r155 : stateCert 654311112 (-257269061117544) (-91342462000959) 654311104 327155548 :=
  extendCert 650116810 4194302 (82962953833780) (-172430292481600) (-257269061117544) (-91342462000959) 650116802 325058397 4194302 2097151 r154 c155 (by decide) (by decide)
theorem r156 : stateCert 658505414 (146368288307475) (244574764082783) 658505406 329252700 :=
  extendCert 654311112 4194302 (-257269061117544) (-91342462000959) (146368288307475) (244574764082783) 654311104 327155548 4194302 2097152 r155 c156 (by decide) (by decide)
theorem r157 : stateCert 662699716 (96475076137272) (-148404866185282) 662699708 331349850 :=
  extendCert 658505414 4194302 (146368288307475) (244574764082783) (96475076137272) (-148404866185282) 658505406 329252700 4194302 2097150 r156 c157 (by decide) (by decide)
theorem r158 : stateCert 666894018 (-255651225790072) (-115064929526595) 666894010 333447001 :=
  extendCert 662699716 4194302 (96475076137272) (-148404866185282) (-255651225790072) (-115064929526595) 662699708 331349850 4194302 2097151 r157 c158 (by decide) (by decide)
theorem r159 : stateCert 671088320 (133959473476881) (269975703988327) 671088312 335544153 :=
  extendCert 666894018 4194302 (-255651225790072) (-115064929526595) (133959473476881) (269975703988327) 666894010 333447001 4194302 2097152 r158 c159 (by decide) (by decide)
theorem r160 : stateCert 675282622 (145064934544576) (-120160389495360) 675282614 337641303 :=
  extendCert 671088320 4194302 (133959473476881) (269975703988327) (145064934544576) (-120160389495360) 671088312 335544153 4194302 2097150 r159 c160 (by decide) (by decide)
theorem r161 : stateCert 679476924 (-277668679378568) (-157186298750763) 679476916 339738454 :=
  extendCert 675282622 4194302 (145064934544576) (-120160389495360) (-277668679378568) (-157186298750763) 675282614 337641303 4194302 2097151 r160 c161 (by decide) (by decide)
theorem r162 : stateCert 683671226 (112499031847491) (276539621976855) 683671218 341835606 :=
  extendCert 679476924 4194302 (-277668679378568) (-157186298750763) (112499031847491) (276539621976855) 679476916 339738454 4194302 2097152 r161 c162 (by decide) (by decide)
theorem r163 : stateCert 687865528 (164732801947844) (-103212398214210) 687865520 343932756 :=
  extendCert 683671226 4194302 (112499031847491) (276539621976855) (164732801947844) (-103212398214210) 683671218 341835606 4194302 2097150 r162 c163 (by decide) (by decide)
theorem r164 : stateCert 692059830 (-262464218326656) (-162891915340599) 692059822 346029907 :=
  extendCert 687865528 4194302 (164732801947844) (-103212398214210) (-262464218326656) (-162891915340599) 687865520 343932756 4194302 2097151 r163 c164 (by decide) (by decide)
theorem r165 : stateCert 696254132 (105165895283521) (266607090674455) 696254124 348127059 :=
  extendCert 692059830 4194302 (-262464218326656) (-162891915340599) (105165895283521) (266607090674455) 692059822 346029907 4194302 2097152 r164 c165 (by decide) (by decide)
theorem r166 : stateCert 700448434 (162829699423540) (-107106876587584) 700448426 350224209 :=
  extendCert 696254132 4194302 (105165895283521) (266607090674455) (162829699423540) (-107106876587584) 696254124 348127059 4194302 2097150 r165 c166 (by decide) (by decide)
theorem r167 : stateCert 704642736 (-272189894943360) (-171173304348351) 704642728 352321360 :=
  extendCert 700448434 4194302 (162829699423540) (-107106876587584) (-272189894943360) (-171173304348351) 700448426 350224209 4194302 2097151 r166 c167 (by decide) (by decide)
theorem r168 : stateCert 708837038 (98358489560643) (263173432093079) 708837030 354418512 :=
  extendCert 704642736 4194302 (-272189894943360) (-171173304348351) (98358489560643) (263173432093079) 704642728 352321360 4194302 2097152 r167 c168 (by decide) (by decide)
theorem r169 : stateCert 713031340 (166857695074568) (-95409516379442) 713031332 356515662 :=
  extendCert 708837038 4194302 (98358489560643) (263173432093079) (166857695074568) (-95409516379442) 708837030 354418512 4194302 2097150 r168 c169 (by decide) (by decide)
theorem r170 : stateCert 717225642 (-261778013413504) (-161066529075395) 717225634 358612813 :=
  extendCert 713031340 4194302 (166857695074568) (-95409516379442) (-261778013413504) (-161066529075395) 713031332 356515662 4194302 2097151 r169 c170 (by decide) (by decide)
theorem r171 : stateCert 721419944 (102040568378945) (269175648889695) 721419936 360709965 :=
  extendCert 717225642 4194302 (-261778013413504) (-161066529075395) (102040568378945) (269175648889695) 717225634 358612813 4194302 2097152 r170 c171 (by decide) (by decide)
theorem r172 : stateCert 725614246 (159014870883584) (-111503429927024) 725614238 362807115 :=
  extendCert 721419944 4194302 (102040568378945) (269175648889695) (159014870883584) (-111503429927024) 721419936 360709965 4194302 2097150 r171 c172 (by decide) (by decide)
theorem r173 : stateCert 729808548 (-267867413012096) (-160009820320459) 729808540 364904266 :=
  extendCert 725614246 4194302 (159014870883584) (-111503429927024) (-267867413012096) (-160009820320459) 725614238 362807115 4194302 2097151 r172 c173 (by decide) (by decide)
theorem r174 : stateCert 734002850 (109989613318979) (263298690789087) 734002842 367001418 :=
  extendCert 729808548 4194302 (-267867413012096) (-160009820320459) (109989613318979) (263298690789087) 729808540 364904266 4194302 2097152 r173 c174 (by decide) (by decide)
theorem r175 : stateCert 738197152 (170855428825348) (-101896376615666) 738197144 369098568 :=
  extendCert 734002850 4194302 (109989613318979) (263298690789087) (170855428825348) (-101896376615666) 734002842 367001418 4194302 2097150 r174 c175 (by decide) (by decide)
theorem r176 : stateCert 742391454 (-306794572275848) (-168850494599575) 742391446 371195719 :=
  extendCert 738197152 4194302 (170855428825348) (-101896376615666) (-306794572275848) (-168850494599575) 738197144 369098568 4194302 2097151 r175 c176 (by decide) (by decide)
theorem r177 : stateCert 746585756 (130922260509249) (305879717981663) 746585748 373292871 :=
  extendCert 742391454 4194302 (-306794572275848) (-168850494599575) (130922260509249) (305879717981663) 742391446 371195719 4194302 2097152 r176 c177 (by decide) (by decide)
theorem r178 : stateCert 750780058 (170160050971860) (-133697404995152) 750780050 375390021 :=
  extendCert 746585756 4194302 (130922260509249) (305879717981663) (170160050971860) (-133697404995152) 746585748 373292871 4194302 2097150 r177 c178 (by decide) (by decide)
theorem r179 : stateCert 754974360 (-302645625479752) (-158138531590751) 754974352 377487172 :=
  extendCert 750780058 4194302 (170160050971860) (-133697404995152) (-302645625479752) (-158138531590751) 750780050 375390021 4194302 2097151 r178 c179 (by decide) (by decide)
theorem r180 : stateCert 759168662 (143201018360387) (303458732158431) 759168654 379584324 :=
  extendCert 754974360 4194302 (-302645625479752) (-158138531590751) (143201018360387) (303458732158431) 754974352 377487172 4194302 2097152 r179 c180 (by decide) (by decide)
theorem r181 : stateCert 763362964 (156896944498968) (-145652463241234) 763362956 381681474 :=
  extendCert 759168662 4194302 (143201018360387) (303458732158431) (156896944498968) (-145652463241234) 759168654 379584324 4194302 2097150 r180 c181 (by decide) (by decide)
theorem r182 : stateCert 767557266 (-305372485116792) (-158028829569379) 767557258 383778625 :=
  extendCert 763362964 4194302 (156896944498968) (-145652463241234) (-305372485116792) (-158028829569379) 763362956 381681474 4194302 2097151 r181 c182 (by decide) (by decide)
theorem r183 : stateCert 771751568 (155997823087169) (307692261289447) 771751560 385875777 :=
  extendCert 767557266 4194302 (-305372485116792) (-158028829569379) (155997823087169) (307692261289447) 767557258 383778625 4194302 2097152 r182 c183 (by decide) (by decide)
theorem r184 : stateCert 775945870 (149299168323392) (-159714488158160) 775945862 387972927 :=
  extendCert 771751568 4194302 (155997823087169) (307692261289447) (149299168323392) (-159714488158160) 771751560 385875777 4194302 2097150 r183 c184 (by decide) (by decide)
theorem r185 : stateCert 780140172 (-310341535786344) (-145734775090539) 780140164 390070078 :=
  extendCert 775945870 4194302 (149299168323392) (-159714488158160) (-310341535786344) (-145734775090539) 775945862 387972927 4194302 2097151 r184 c185 (by decide) (by decide)
theorem r186 : stateCert 784334474 (158966954111539) (303539699002807) 784334466 392167230 :=
  extendCert 780140172 4194302 (-310341535786344) (-145734775090539) (158966954111539) (303539699002807) 780140164 390070078 4194302 2097152 r185 c186 (by decide) (by decide)
theorem r187 : stateCert 788528776 (137724436981060) (-159253467039698) 788528768 394264380 :=
  extendCert 784334474 4194302 (158966954111539) (303539699002807) (137724436981060) (-159253467039698) 784334466 392167230 4194302 2097150 r186 c187 (by decide) (by decide)
theorem r188 : stateCert 792723078 (-294048032089728) (-138891235437687) 792723070 396361531 :=
  extendCert 788528776 4194302 (137724436981060) (-159253467039698) (-294048032089728) (-138891235437687) 788528768 394264380 4194302 2097151 r187 c188 (by decide) (by decide)
theorem r189 : stateCert 796917380 (159203697406257) (295353407451319) 796917372 398458683 :=
  extendCert 792723078 4194302 (-294048032089728) (-138891235437687) (159203697406257) (295353407451319) 792723070 396361531 4194302 2097152 r188 c189 (by decide) (by decide)
theorem r190 : stateCert 801111682 (117583426921300) (-190112286967760) 801111674 400555833 :=
  extendCert 796917380 4194302 (159203697406257) (295353407451319) (117583426921300) (-190112286967760) 796917372 398458683 4194302 2097150 r189 c190 (by decide) (by decide)
theorem r191 : stateCert 805305984 (-343187214297216) (-150207622818943) 805305976 402652984 :=
  extendCert 801111682 4194302 (117583426921300) (-190112286967760) (-343187214297216) (-150207622818943) 801111674 400555833 4194302 2097151 r190 c191 (by decide) (by decide)
theorem r192 : stateCert 809500286 (213779762950451) (381331102970039) 809500278 404750136 :=
  extendCert 805305984 4194302 (-343187214297216) (-150207622818943) (213779762950451) (381331102970039) 805305976 402652984 4194302 2097152 r191 c192 (by decide) (by decide)
theorem r193 : stateCert 813694588 (201914426106792) (-181569177585794) 813694580 406847286 :=
  extendCert 809500286 4194302 (213779762950451) (381331102970039) (201914426106792) (-181569177585794) 809500278 404750136 4194302 2097150 r192 c193 (by decide) (by decide)
theorem r194 : stateCert 817888890 (-384286821705856) (-206248645503875) 817888882 408944437 :=
  extendCert 813694588 4194302 (201914426106792) (-181569177585794) (-384286821705856) (-206248645503875) 813694580 406847286 4194302 2097151 r193 c194 (by decide) (by decide)
theorem r195 : stateCert 822083192 (189942912561457) (399916030439615) 822083184 411041589 :=
  extendCert 817888890 4194302 (-384286821705856) (-206248645503875) (189942912561457) (399916030439615) 817888882 408944437 4194302 2097152 r194 c195 (by decide) (by decide)
theorem r196 : stateCert 826277494 (212570294495136) (-192365047647360) 826277486 413138739 :=
  extendCert 822083192 4194302 (189942912561457) (399916030439615) (212570294495136) (-192365047647360) 822083184 411041589 4194302 2097150 r195 c196 (by decide) (by decide)
theorem r197 : stateCert 830471796 (-400537912600704) (-202439533800331) 830471788 415235890 :=
  extendCert 826277494 4194302 (212570294495136) (-192365047647360) (-400537912600704) (-202439533800331) 826277486 413138739 4194302 2097151 r196 c197 (by decide) (by decide)
theorem r198 : stateCert 834666098 (185747669037363) (403014211809471) 834666090 417333042 :=
  extendCert 830471796 4194302 (-400537912600704) (-202439533800331) (185747669037363) (403014211809471) 830471788 415235890 4194302 2097152 r197 c198 (by decide) (by decide)
theorem r199 : stateCert 838860400 (218093425306276) (-195251651547266) 838860392 419430192 :=
  extendCert 834666098 4194302 (185747669037363) (403014211809471) (218093425306276) (-195251651547266) 834666090 417333042 4194302 2097150 r198 c199 (by decide) (by decide)
theorem r200 : stateCert 843054702 (-397980452514920) (-208998640921495) 843054694 421527343 :=
  extendCert 838860400 4194302 (218093425306276) (-195251651547266) (-397980452514920) (-208998640921495) 838860392 419430192 4194302 2097151 r199 c200 (by decide) (by decide)
theorem r201 : stateCert 847249004 (185666651861329) (394878587449535) 847248996 423624495 :=
  extendCert 843054702 4194302 (-397980452514920) (-208998640921495) (185666651861329) (394878587449535) 843054694 421527343 4194302 2097152 r200 c201 (by decide) (by decide)
theorem r202 : stateCert 851443306 (208717046131316) (-183024500412544) 851443298 425721645 :=
  extendCert 847249004 4194302 (185666651861329) (394878587449535) (208717046131316) (-183024500412544) 847248996 423624495 4194302 2097150 r201 c202 (by decide) (by decide)
theorem r203 : stateCert 855637608 (-388081752469640) (-205992855874495) 855637600 427818796 :=
  extendCert 851443306 4194302 (208717046131316) (-183024500412544) (-388081752469640) (-205992855874495) 851443298 425721645 4194302 2097151 r202 c203 (by decide) (by decide)
theorem r204 : stateCert 859831910 (194606139748947) (394365305303487) 859831902 429915948 :=
  extendCert 855637608 4194302 (-388081752469640) (-205992855874495) (194606139748947) (394365305303487) 855637600 427818796 4194302 2097152 r203 c204 (by decide) (by decide)
theorem r205 : stateCert 864026212 (199496846059896) (-194400476269698) 864026204 432013098 :=
  extendCert 859831910 4194302 (194606139748947) (394365305303487) (199496846059896) (-194400476269698) 859831902 429915948 4194302 2097150 r204 c205 (by decide) (by decide)
theorem r206 : stateCert 868220514 (-392248164348056) (-203635745106883) 868220506 434110249 :=
  extendCert 864026212 4194302 (199496846059896) (-194400476269698) (-392248164348056) (-203635745106883) 864026204 432013098 4194302 2097151 r205 c206 (by decide) (by decide)
theorem r207 : stateCert 872414816 (175998210716433) (382451569341127) 872414808 436207401 :=
  extendCert 868220514 4194302 (-392248164348056) (-203635745106883) (175998210716433) (382451569341127) 868220506 434110249 4194302 2097152 r206 c207 (by decide) (by decide)
theorem r208 : stateCert 876609118 (203206443706688) (-178551812066432) 876609110 438304551 :=
  extendCert 872414816 4194302 (175998210716433) (382451569341127) (203206443706688) (-178551812066432) 872414808 436207401 4194302 2097150 r207 c208 (by decide) (by decide)
theorem r209 : stateCert 880803420 (-383261188550888) (-202797375040427) 880803412 440401702 :=
  extendCert 876609118 4194302 (203206443706688) (-178551812066432) (-383261188550888) (-202797375040427) 876609110 438304551 4194302 2097151 r208 c209 (by decide) (by decide)
theorem r210 : stateCert 884997722 (180129465938755) (384379741221559) 884997714 442498854 :=
  extendCert 880803420 4194302 (-383261188550888) (-202797375040427) (180129465938755) (384379741221559) 880803412 440401702 4194302 2097152 r209 c210 (by decide) (by decide)
theorem r211 : stateCert 889192024 (206973805307972) (-175855193361538) 889192016 444596004 :=
  extendCert 884997722 4194302 (180129465938755) (384379741221559) (206973805307972) (-175855193361538) 884997714 442498854 4194302 2097150 r210 c211 (by decide) (by decide)
theorem r212 : stateCert 893386326 (-389428484762976) (-209838189587511) 893386318 446693155 :=
  extendCert 889192024 4194302 (206973805307972) (-175855193361538) (-389428484762976) (-209838189587511) 889192016 444596004 4194302 2097151 r211 c212 (by decide) (by decide)
theorem r213 : stateCert 897580628 (177724133258305) (386741151150903) 897580620 448790307 :=
  extendCert 893386326 4194302 (-389428484762976) (-209838189587511) (177724133258305) (386741151150903) 893386318 446693155 4194302 2097152 r212 c213 (by decide) (by decide)
theorem r214 : stateCert 901774930 (212723126544372) (-179422180477056) 901774922 450887457 :=
  extendCert 897580628 4194302 (177724133258305) (386741151150903) (212723126544372) (-179422180477056) 897580620 448790307 4194302 2097150 r213 c214 (by decide) (by decide)
theorem r215 : stateCert 905969232 (-390456047299808) (-214468319522047) 905969224 452984608 :=
  extendCert 901774930 4194302 (212723126544372) (-179422180477056) (-390456047299808) (-214468319522047) 901774922 450887457 4194302 2097151 r214 c215 (by decide) (by decide)
theorem r216 : stateCert 910163534 (166146092609859) (384002337748023) 910163526 455081760 :=
  extendCert 905969232 4194302 (-390456047299808) (-214468319522047) (166146092609859) (384002337748023) 905969224 452984608 4194302 2097152 r215 c216 (by decide) (by decide)
theorem r217 : stateCert 914357836 (221392371231560) (-162858890759282) 914357828 457178910 :=
  extendCert 910163534 4194302 (166146092609859) (384002337748023) (221392371231560) (-162858890759282) 910163526 455081760 4194302 2097150 r216 c217 (by decide) (by decide)
theorem r218 : stateCert 918552138 (-384341146332384) (-223730504576259) 918552130 459276061 :=
  extendCert 914357836 4194302 (221392371231560) (-162858890759282) (-384341146332384) (-223730504576259) 914357828 457178910 4194302 2097151 r217 c218 (by decide) (by decide)
theorem r219 : stateCert 922746440 (159056930320961) (383012213568703) 922746432 461373213 :=
  extendCert 918552138 4194302 (-384341146332384) (-223730504576259) (159056930320961) (383012213568703) 918552130 459276061 4194302 2097152 r218 c219 (by decide) (by decide)
theorem r220 : stateCert 926940742 (231161597307968) (-156089888082928) 926940734 463470363 :=
  extendCert 922746440 4194302 (159056930320961) (383012213568703) (231161597307968) (-156089888082928) 922746432 461373213 4194302 2097150 r219 c220 (by decide) (by decide)
theorem r221 : stateCert 931135044 (-387172007931104) (-228624607227147) 931135036 465567514 :=
  extendCert 926940742 4194302 (231161597307968) (-156089888082928) (-387172007931104) (-228624607227147) 926940734 463470363 4194302 2097151 r220 c221 (by decide) (by decide)
theorem r222 : stateCert 935329346 (155319369249603) (385910410524095) 935329338 467664666 :=
  extendCert 931135044 4194302 (-387172007931104) (-228624607227147) (155319369249603) (385910410524095) 931135036 465567514 4194302 2097152 r221 c222 (by decide) (by decide)
theorem r223 : stateCert 939523648 (218263814712644) (-151842685520626) 939523640 469761816 :=
  extendCert 935329346 4194302 (155319369249603) (385910410524095) (218263814712644) (-151842685520626) 935329338 467664666 4194302 2097150 r222 c223 (by decide) (by decide)
theorem r224 : stateCert 943717950 (-367648823045352) (-227831401426199) 943717942 471858967 :=
  extendCert 939523648 4194302 (218263814712644) (-151842685520626) (-367648823045352) (-227831401426199) 939523640 469761816 4194302 2097151 r223 c224 (by decide) (by decide)
theorem r225 : stateCert 947912252 (134478493430721) (361332913157695) 947912244 473956119 :=
  extendCert 943717950 4194302 (-367648823045352) (-227831401426199) (134478493430721) (361332913157695) 943717942 471858967 4194302 2097152 r224 c225 (by decide) (by decide)
theorem r226 : stateCert 952106554 (233267481848148) (-131241354790544) 952106546 476053269 :=
  extendCert 947912252 4194302 (134478493430721) (361332913157695) (233267481848148) (-131241354790544) 947912244 473956119 4194302 2097150 r225 c226 (by decide) (by decide)
theorem r227 : stateCert 956300856 (-362292050914408) (-226978401627295) 956300848 478150420 :=
  extendCert 952106554 4194302 (233267481848148) (-131241354790544) (-362292050914408) (-226978401627295) 952106546 476053269 4194302 2097151 r226 c227 (by decide) (by decide)
theorem r228 : stateCert 960495158 (139424802583491) (364642353231423) 960495150 480247572 :=
  extendCert 956300856 4194302 (-362292050914408) (-226978401627295) (139424802583491) (364642353231423) 956300848 478150420 4194302 2097152 r227 c228 (by decide) (by decide)
theorem r229 : stateCert 964689460 (230616568474072) (-137386932897298) 964689452 482344722 :=
  extendCert 960495158 4194302 (139424802583491) (364642353231423) (230616568474072) (-137386932897298) 960495150 480247572 4194302 2097150 r228 c229 (by decide) (by decide)
theorem r230 : stateCert 968883762 (-366847492877400) (-229564999543971) 968883754 484441873 :=
  extendCert 964689460 4194302 (230616568474072) (-137386932897298) (-366847492877400) (-229564999543971) 964689452 482344722 4194302 2097151 r229 c230 (by decide) (by decide)
theorem r231 : stateCert 973078064 (135257962886081) (374503094826567) 973078056 486539025 :=
  extendCert 968883762 4194302 (-366847492877400) (-229564999543971) (135257962886081) (374503094826567) 968883754 484441873 4194302 2097152 r230 c231 (by decide) (by decide)
theorem r232 : stateCert 977272366 (227634271529536) (-139051534715280) 977272358 488636175 :=
  extendCert 973078064 4194302 (135257962886081) (374503094826567) (227634271529536) (-139051534715280) 973078056 486539025 4194302 2097150 r231 c232 (by decide) (by decide)
theorem r233 : stateCert 981466668 (-367235289836488) (-229624613186603) 981466660 490733326 :=
  extendCert 977272366 4194302 (227634271529536) (-139051534715280) (-367235289836488) (-229624613186603) 977272358 488636175 4194302 2097151 r232 c233 (by decide) (by decide)
theorem r234 : stateCert 985660970 (137438027887603) (367602961430103) 985660962 492830478 :=
  extendCert 981466668 4194302 (-367235289836488) (-229624613186603) (137438027887603) (367602961430103) 981466660 490733326 4194302 2097152 r233 c234 (by decide) (by decide)
theorem r235 : stateCert 989855272 (225115612949060) (-139560639334802) 989855264 494927628 :=
  extendCert 985660970 4194302 (137438027887603) (367602961430103) (225115612949060) (-139560639334802) 985660962 492830478 4194302 2097150 r234 c235 (by decide) (by decide)
theorem r236 : stateCert 994049574 (-362604501397408) (-225934921706487) 994049566 497024779 :=
  extendCert 989855272 4194302 (225115612949060) (-139560639334802) (-362604501397408) (-225934921706487) 989855264 494927628 4194302 2097151 r235 c236 (by decide) (by decide)
theorem r237 : stateCert 998243876 (135033634731057) (361218140223127) 998243868 499121931 :=
  extendCert 994049574 4194302 (-362604501397408) (-225934921706487) (135033634731057) (361218140223127) 994049566 497024779 4194302 2097152 r236 c237 (by decide) (by decide)
theorem r238 : stateCert 1002438178 (227136499919444) (-132988416625040) 1002438170 501219081 :=
  extendCert 998243876 4194302 (135033634731057) (361218140223127) (227136499919444) (-132988416625040) 998243868 499121931 4194302 2097150 r237 c238 (by decide) (by decide)
theorem r239 : stateCert 1006632480 (-368669322374944) (-230442041092991) 1006632472 503316232 :=
  extendCert 1002438178 4194302 (227136499919444) (-132988416625040) (-368669322374944) (-230442041092991) 1002438170 501219081 4194302 2097151 r238 c239 (by decide) (by decide)
theorem r240 : stateCert 1010826782 (138179077518515) (365867274549015) 1010826774 505413384 :=
  extendCert 1006632480 4194302 (-368669322374944) (-230442041092991) (138179077518515) (365867274549015) 1006632472 503316232 4194302 2097152 r239 c240 (by decide) (by decide)
theorem r241 : stateCert 1015021084 (229019830496744) (-134456607574530) 1015021076 507510534 :=
  extendCert 1010826782 4194302 (138179077518515) (365867274549015) (229019830496744) (-134456607574530) 1010826774 505413384 4194302 2097150 r240 c241 (by decide) (by decide)
theorem r242 : stateCert 1019215386 (-361707843088224) (-228349741902723) 1019215378 509607685 :=
  extendCert 1015021084 4194302 (229019830496744) (-134456607574530) (-361707843088224) (-228349741902723) 1015021076 507510534 4194302 2097151 r241 c242 (by decide) (by decide)
theorem r243 : stateCert 1023409688 (133847418451121) (361905234327327) 1023409680 511704837 :=
  extendCert 1019215386 4194302 (-361707843088224) (-228349741902723) (133847418451121) (361905234327327) 1019215378 509607685 4194302 2097152 r242 c243 (by decide) (by decide)
theorem r244 : stateCert 1027603990 (229183227996640) (-129178562529792) 1027603982 513801987 :=
  extendCert 1023409688 4194302 (133847418451121) (361905234327327) (229183227996640) (-129178562529792) 1023409680 511704837 4194302 2097150 r243 c244 (by decide) (by decide)
theorem r245 : stateCert 1031798292 (-359734448222048) (-229305493760907) 1031798284 515899138 :=
  extendCert 1027603990 4194302 (229183227996640) (-129178562529792) (-359734448222048) (-229305493760907) 1027603982 513801987 4194302 2097151 r244 c245 (by decide) (by decide)
theorem r246 : stateCert 1035992594 (128246110008435) (360302976644895) 1035992586 517996290 :=
  extendCert 1031798292 4194302 (-359734448222048) (-229305493760907) (128246110008435) (360302976644895) 1031798284 515899138 4194302 2097152 r245 c246 (by decide) (by decide)
theorem r247 : stateCert 1040186896 (231993147435492) (-129167405681154) 1040186888 520093440 :=
  extendCert 1035992594 4194302 (128246110008435) (360302976644895) (231993147435492) (-129167405681154) 1035992586 517996290 4194302 2097150 r246 c247 (by decide) (by decide)
theorem r248 : stateCert 1044381198 (-362060634386248) (-236358253685655) 1044381190 522190591 :=
  extendCert 1040186896 4194302 (231993147435492) (-129167405681154) (-362060634386248) (-236358253685655) 1040186888 520093440 4194302 2097151 r247 c248 (by decide) (by decide)
theorem r249 : stateCert 1048575500 (126092905329745) (364036494407455) 1048575492 524287743 :=
  extendCert 1044381198 4194302 (-362060634386248) (-236358253685655) (126092905329745) (364036494407455) 1044381190 522190591 4194302 2097152 r248 c249 (by decide) (by decide)
theorem r250 : stateCert 1052769802 (238604918236660) (-126966855698944) 1052769794 526384893 :=
  extendCert 1048575500 4194302 (126092905329745) (364036494407455) (238604918236660) (-126966855698944) 1048575492 524287743 4194302 2097150 r249 c250 (by decide) (by decide)
theorem r251 : stateCert 1056964104 (-366739321777960) (-238932704897919) 1056964096 528482044 :=
  extendCert 1052769802 4194302 (238604918236660) (-126966855698944) (-366739321777960) (-238932704897919) 1052769794 526384893 4194302 2097151 r250 c251 (by decide) (by decide)
theorem r252 : stateCert 1061158406 (129156341085267) (367921795643167) 1061158398 530579196 :=
  extendCert 1056964104 4194302 (-366739321777960) (-238932704897919) (129156341085267) (367921795643167) 1056964096 528482044 4194302 2097152 r251 c252 (by decide) (by decide)
theorem r253 : stateCert 1065352708 (237573475968504) (-131058164369922) 1065352700 532676346 :=
  extendCert 1061158406 4194302 (129156341085267) (367921795643167) (237573475968504) (-131058164369922) 1061158398 530579196 4194302 2097150 r252 c253 (by decide) (by decide)
theorem r254 : stateCert 1069547010 (-368924143120184) (-237624103021443) 1069547002 534773497 :=
  extendCert 1065352708 4194302 (237573475968504) (-131058164369922) (-368924143120184) (-237624103021443) 1065352700 532676346 4194302 2097151 r253 c254 (by decide) (by decide)
theorem r255 : stateCert 1073741312 (131444904342609) (368717404780327) 1073741304 536870649 :=
  extendCert 1069547010 4194302 (-368924143120184) (-237624103021443) (131444904342609) (368717404780327) 1069547002 534773497 4194302 2097152 r254 c255 (by decide) (by decide)
theorem r256 : stateCert 1077935614 (207168148382208) (-244796984986112) 1077935606 538967799 :=
  extendCert 1073741312 4194302 (131444904342609) (368717404780327) (207168148382208) (-244796984986112) 1073741304 536870649 4194302 2097150 r255 c256 (by decide) (by decide)
theorem r257 : stateCert 1082129916 (-542851100306632) (-63053903179499) 1082129908 541064950 :=
  extendCert 1077935614 4194302 (207168148382208) (-244796984986112) (-542851100306632) (-63053903179499) 1077935606 538967799 4194302 2097151 r256 c257 (by decide) (by decide)
theorem r258 : stateCert 1086324218 (464382346964483) (542578888883415) 1086324210 543162102 :=
  extendCert 1082129916 4194302 (-542851100306632) (-63053903179499) (464382346964483) (542578888883415) 1082129908 541064950 4194302 2097152 r257 c258 (by decide) (by decide)
theorem r259 : stateCert 1090518520 (84903721214468) (-372518256183810) 1090518512 545259252 :=
  extendCert 1086324218 4194302 (464382346964483) (542578888883415) (84903721214468) (-372518256183810) 1086324210 543162102 4194302 2097150 r258 c259 (by decide) (by decide)
theorem r260 : stateCert 1094712822 (-406769616547008) (-104089383876343) 1094712814 547356403 :=
  extendCert 1090518520 4194302 (84903721214468) (-372518256183810) (-406769616547008) (-104089383876343) 1090518512 545259252 4194302 2097151 r259 c260 (by decide) (by decide)
theorem r261 : stateCert 1098907124 (294184318969345) (406319558245591) 1098907116 549453555 :=
  extendCert 1094712822 4194302 (-406769616547008) (-104089383876343) (294184318969345) (406319558245591) 1094712814 547356403 4194302 2097152 r260 c261 (by decide) (by decide)
theorem r262 : stateCert 1103101426 (150793456231924) (-285644774771200) 1103101418 551550705 :=
  extendCert 1098907124 4194302 (294184318969345) (406319558245591) (150793456231924) (-285644774771200) 1098907116 549453555 4194302 2097150 r261 c262 (by decide) (by decide)
theorem r263 : stateCert 1107295728 (-367846735473856) (-34378730192639) 1107295720 553647856 :=
  extendCert 1103101426 4194302 (150793456231924) (-285644774771200) (-367846735473856) (-34378730192639) 1103101418 551550705 4194302 2097151 r262 c263 (by decide) (by decide)
theorem r264 : stateCert 1111490030 (306355836853763) (334794830332119) 1111490022 555745008 :=
  extendCert 1107295728 4194302 (-367846735473856) (-34378730192639) (306355836853763) (334794830332119) 1107295720 553647856 4194302 2097152 r263 c264 (by decide) (by decide)
theorem r265 : stateCert 1115684332 (471601554888) (-315694496678386) 1115684324 557842160 :=
  extendCert 1111490030 4194302 (306355836853763) (334794830332119) (471601554888) (-315694496678386) 1111490022 555745008 4194302 2097152 r264 c265 (by decide) (by decide)
theorem r266 : stateCert 1119145382 (322831277612563) (322832402612607) 1119145374 559572687 :=
  extendCert 1115684332 3461050 (471601554888) (-315694496678386) (322831277612563) (322832402612607) 1115684324 557842160 3461050 1730527 r265 c266 (by decide) (by decide)

theorem mc_eq (n : ℕ) : mc 0 n = ((Finset.range n).filter (fun k => a k < 0)).card := by
  simp [mc,Finset.sum_boole]
theorem nc_eq (n : ℕ) : nc 0 n = ((Finset.range n).filter (fun k => a k < 0)).card +
    ((Finset.range n).filter (fun k => 0 < a k)).card := by
  rw [← mc_eq]
  have hp : (∑ i ∈ Finset.range n, (if 0< a i then 1 else 0 : ℕ)) = ((Finset.range n).filter (fun k => 0 < a k)).card := by simp [Finset.sum_boole]
  rw [← hp]
  simp only [mc,nc,Nat.zero_add,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : a i< 0 <;> by_cases h' : 0< a i <;> simp [h,h',show a i≠ 0 ↔ a i< 0 ∨ 0< a i by omega] <;> omega
theorem counterexample : ¬ ((Finset.range 1119145382).filter (fun k => a k < 0)).card <
        ((Finset.range 1119145382).filter (fun k => 0 < a k)).card := by
  have h := r266
  rcases h with ⟨_,_,hnz,hneg⟩
  rw [mc_eq] at hneg
  rw [nc_eq] at hnz
  omega
end DottyXor

theorem OMA.disproof : ¬ (OMA.R_OeisA182510_conjecture2_R1.H2) := by
  intro h
  exact DottyXor.counterexample (h 1119145382 (by decide))
