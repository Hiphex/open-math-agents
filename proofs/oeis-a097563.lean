import OMAStatements.S_oeis_a097563
import Mathlib
namespace Z1n
def mask (n: Nat): Nat:= (1 <<< n)-1
def pack (b N K: Nat): Nat:= (List.range K).foldl
  (fun p i => (p + (p <<< (b*(i+1)^2))) &&& mask (b*(N+1))) 1
def getDigit (b N K j: Nat): Nat:= (pack b N K >>> (b*j)) &&& mask b
def repunit (b N: Nat): Nat:= mask (b*N) / mask b
def strictCheck (b N K start: Nat): Bool:=
  let p:= pack b N K
  let ones:= repunit b (N+1)
  let guard:= ones <<< (b-1)
  let prev:= (p <<< b) &&& mask (b*(N+1))
  let diff:= p+guard-prev-ones
  let target:= guard - ((repunit b start) <<< (b-1))
  diff &&& target == target
def earlyCheck (b N K stop limit: Nat): Bool:=
  let p:= pack b N K &&& mask (b*stop)
  let ones:= repunit b stop
  let guard:= ones <<< (b-1)
  let diff:= guard+limit*ones-p
  diff &&& guard == guard
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strict100k: strictCheck 128 100000 316 37163 = true:= by decide +kernel
end Z1n
namespace Z1n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem earlyMax100k: earlyCheck 128 100000 316 37163 34189857569982621 = true:= by decide +kernel
end Z1n
namespace Z1n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first100k: getDigit 128 100000 316 37163 = 34194598301334385:= by decide +kernel
end Z1n
namespace Z2r
abbrev D: Nat:= 16777216
abbrev Q: Nat:= D
abbrev QS: Nat:= 1099511627776
abbrev QW: Nat:= 281474976710656
abbrev R: Nat:= 65536
abbrev E: Nat:= 4611686018427387904
abbrev L: Nat:= 40
abbrev G: Nat:= 549755813888
def cd (n d: Nat): Nat:= (n+d-1)/d
def weightStep (x:Nat): Nat:= x*x/QW
def z7r (a k:Nat): Nat:=
  let x:= (List.range 16).foldl (fun x _=>weightStep x) (QW-cd (QW*k*k) (a*a*65536))
  Q*4*x*QW/((QW+x)^2)
def sinStep (s c: Nat): Nat×Nat:= (2*s*c/QS,2*c*c/QS-QS)
def sinCalc (j: Nat): Nat:=
  let lo:=QS*3141592*j/(1000000*512*16)
  let hi:=cd (QS*3141593*j) (1000000*512*16)
  let sc:Nat×Nat:= (List.range 4).foldl (fun p _=>sinStep p.1 p.2) (lo-cd (hi^3) (6*QS^2),QS-cd (hi^2) (2*QS))
  Q*sc.1^2/QS^2
def hCalc (j:Nat): Nat:=
  let x:=j*Q/1024
  ((List.range 8).foldl (fun p i=>(p.1*x/Q,p.2+p.1/(i+1))) (x,0)).2
def get (width data j: Nat): Nat:= (data >>> (width*j)) &&& ((1 <<< width)-1)
def expStep (a:Nat): Nat:= cd (a*a) E
def expUpper (s:Nat): Nat:= (List.range 16).foldl (fun a _=>expStep a) (cd (E*(2*Q*65536)) (2*Q*65536+s))
def normRate (norm fac s: Nat): Nat:= cd (norm*cd (fac*expUpper s) Q*R) E
def level (lo hi k J:Nat): Nat:=
  let m:=(k*k*lo)%D
  let len:=k*k*(hi-lo)
  if m+len≥ D then 0 else min m (D-m-len)*(2*J)/D
def term (z76 z8a weights k j: Nat): Nat:=
  let y:=get 32 weights (k-1)*get 32 z76 j/Q
  get 32 z8a (y*1024/Q)
def scalar (z76 z8a weights K J lo hi: Nat): Nat:=
  (List.range K).foldl (fun s i=>if s≥160*Q then s else
    s+term z76 z8a weights (i+1) (level lo hi (i+1) J*256/J)) 0
def rate (z76 z8a weights a norm lo hi: Nat): Nat:=
  let fac:=min (2*Q) (cd Q (a*a)+cd (44*hi) 7)
  normRate norm fac (scalar z76 z8a weights (4*a) 256 lo hi)
def rep: Nat → Nat
| 0=>1
| e+1=>let r:=rep e; r+(r <<< (L*(2^e)))
def idx: Nat→Nat
| 0=>0
| e+1=>let t:=idx e; t+((t+(2^e)*rep e) <<< (L*(2^e)))
def geMask (e x t:Nat): Nat:= (((x+G*rep e-t*rep e) &&& (G*rep e)) >>> (L-1))
def leMask (e x t:Nat): Nat:= (((t*rep e+G*rep e-x) &&& (G*rep e)) >>> (L-1))
def phase (e start width k:Nat): Nat:= (((idx e+start*rep e)*width*k*k) &&& ((D-1)*rep e))
def levelMask (e width k J j ph:Nat): Nat:=
  let t:=D*j/(2*J)
  if k*k*width+2*t>D then 0 else geMask e ph t &&& leMask e ph (D-k*k*width-t)
def termPacked (z76 z8a weights e start width k J: Nat): Nat:=
  let ph:=phase e start width k
  (List.range J).foldl (fun s i=>
    let inc:=term z76 z8a weights k ((i+1)*256/J)-term z76 z8a weights k (i*256/J)
    s+inc*levelMask e width k J (i+1) ph) 0
def packedSum (z76 z8a weights e start width K J: Nat): Nat:=
  (List.range K).foldl (fun s k=>s+termPacked z76 z8a weights e start width (k+1) J) 0
def z2 (z76 z8a weights e start width K J T: Nat): Nat:=
  leMask e (packedSum z76 z8a weights e start width K J) (T-1)
def z73 (bad:List Nat): Nat:= bad.foldl (fun p i=>p+(1 <<< (L*i))) 0
def pairs: List Nat → List (Nat×Nat)
| a::b::xs => (a,b)::pairs (b::xs)
| _=>[]
def z7q (cut width: Nat) (p:Nat×List Nat): Bool:=
  (p.2.head? == some (max cut (p.1*width))) && (p.2.getLast? == some ((p.1+1)*width)) &&
  (pairs p.2).all (fun x=>decide (x.1≤ x.2))
def zg (z76 z8a weights a norm: Nat) (xs: List Nat): Nat:=
  (pairs xs).foldl (fun s p=>s+rate z76 z8a weights a norm p.1 p.2*(p.2-p.1)) 0
end Z2r
namespace Zo
open Finset
def enc (B: ℕ) (f: ℕ→ℕ) (N: ℕ): ℕ:= ∑ j∈range N,f j*B^j
@[simp] theorem enc_zero (B: ℕ) (f: ℕ→ℕ): enc B f 0=0:= by simp [enc]
theorem enc_succ (B: ℕ) (f: ℕ→ℕ) (N: ℕ): enc B f (N+1)=enc B f N+f N*B^N:= by
  simp [enc,Finset.sum_range_succ]
theorem enc_shift (B: ℕ) (f: ℕ→ℕ) (N: ℕ): enc B f (N+1)=f 0+B*enc B (fun j=>f (j+1)) N:= by
  unfold enc
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_succ,pow_zero,mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring
theorem enc_lt (B: ℕ) (hB: 0<B) (f: ℕ→ℕ) (N: ℕ) (hf: ∀ j<N,f j<B): enc B f N<B^N:= by
  induction N with
  | zero => simp
  | succ N ih =>
    have hp:= ih (fun j hj=>hf j (by omega))
    rw [enc_succ,pow_succ]
    calc
      _ < B^N+f N*B^N:= Nat.add_lt_add_right hp _
      _ = (f N+1)*B^N:= by ring
      _ ≤ B*B^N:= Nat.mul_le_mul_right _ (by have h:=hf N (by omega); omega)
      _ = B^N*B:= mul_comm _ _
theorem enc_mod (B: ℕ) (hB: 0<B) (f: ℕ→ℕ) (N: ℕ) (hf: f 0<B): enc B f (N+1)%B=f 0:= by
  rw [enc_shift,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf]
theorem enc_div (B: ℕ) (hB: 0<B) (f: ℕ→ℕ) (N: ℕ) (hf: f 0<B): enc B f (N+1)/B=enc B (fun j=>f (j+1)) N:= by
  rw [enc_shift,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt hf,zero_add]
theorem digit (B: ℕ) (hB: 0<B) (f: ℕ→ℕ) (N j: ℕ) (hf: ∀ i<N,f i<B) (hj: j<N):
    enc B f N/B^j%B=f j:= by
  induction j generalizing N f with
  | zero =>
    cases N with
    | zero => omega
    | succ N => simpa using enc_mod B hB f N (hf 0 (by omega))
  | succ j ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,enc_div B hB f N (hf 0 (by omega))]
      exact ih (fun i=>f (i+1)) N (fun i hi=>hf (i+1) (by omega)) (by omega)
lemma enc_add (B: ℕ) (f g: ℕ→ℕ) (N: ℕ): enc B (fun j=>f j+g j) N=enc B f N+enc B g N:= by
  unfold enc; simp only [add_mul,sum_add_distrib]
lemma enc_mul (B c: ℕ) (f: ℕ→ℕ) (N: ℕ): enc B (fun j=>c*f j) N=c*enc B f N:= by
  unfold enc; simp only [Finset.mul_sum,mul_assoc]
lemma enc_sub (B: ℕ) (f g: ℕ→ℕ) (N: ℕ) (h: ∀ j<N,g j≤ f j):
    enc B f N-enc B g N=enc B (fun j=>f j-g j) N:= by
  have he: enc B (fun j=>(f j-g j)+g j) N=enc B f N:= by
    unfold enc; apply sum_congr rfl; intro j hj; change (f j - g j + g j)*B^j = f j*B^j; rw [Nat.sub_add_cancel (h j (mem_range.mp hj))]
  rw [enc_add] at he
  omega
end Zo
namespace Z18
open Finset Zo Z2r
abbrev B: ℕ:= 2^L
lemma B_eq: B=2*G:= by decide
lemma Bpos: 0<B:= by decide
lemma Gpos: 0<G:= by decide
lemma enc_append (b: ℕ) (f: ℕ→ℕ) (N M: ℕ):
    enc b f (N+M)=enc b f N+b^N*enc b (fun i=>f (N+i)) M:= by
  unfold enc
  rw [Finset.sum_range_add,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [pow_add]
  ring
lemma rep_eq (e: ℕ): rep e=enc B (fun _=>1) (2^e):= by
  induction e with
  | zero => simp[rep,enc]
  | succ e ih =>
    rw [rep,ih,Nat.shiftLeft_eq,pow_mul,show 2^(e+1)=2^e+2^e by rw [pow_succ]; omega,enc_append]
    ring
lemma idx_eq (e: ℕ): idx e=enc B id (2^e):= by
  induction e with
  | zero => simp[idx,enc]
  | succ e ih =>
    rw [idx,ih,rep_eq,Nat.shiftLeft_eq,pow_mul,show 2^(e+1)=2^e+2^e by rw [pow_succ]; omega,enc_append]
    have he: enc B (fun i=>id (2^e+i)) (2^e)=enc B id (2^e)+(2^e)*enc B (fun _=>1) (2^e):= by
      unfold enc
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply sum_congr rfl; intro i hi; simp only [id_eq,one_mul]; ring
    rw [he]
    ring
lemma enc_bit (b N: ℕ) (hb:0<b) (f:ℕ→ℕ) (hf:∀ j<N,f j<2^b) (i:ℕ):
    Nat.testBit (enc (2^b) f N) i = if i/b<N then Nat.testBit (f (i/b)) (i%b) else false:= by
  have hd0:= Nat.mod_add_div i b
  have hmod:= Nat.mod_lt i hb
  by_cases hi:i/b<N
  · simp only [hi,if_true]
    have h:=digit (2^b) (by positivity) f N (i/b) hf hi
    rw [←pow_mul] at h
    have he:= congrArg (fun k=>Nat.testBit k (i%b)) h
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow] at he
    simp only [hmod,decide_true,Bool.true_and] at he
    rw [hd0] at he
    exact he
  · simp only [hi,if_false]
    apply Nat.testBit_lt_two_pow
    have hN: N ≤ i/b:= by omega
    have hmul:= Nat.mul_le_mul_left b hN
    have hbi: b*N ≤ i:= by omega
    have hlt:= enc_lt (2^b) (by positivity) f N hf
    rw [←pow_mul] at hlt
    exact hlt.trans_le (Nat.pow_le_pow_right (by decide) hbi)
lemma enc_and (b N: ℕ) (hb:0<b) (f g:ℕ→ℕ) (hf:∀ j<N,f j<2^b) (hg:∀ j<N,g j<2^b):
    enc (2^b) f N &&& enc (2^b) g N=enc (2^b) (fun j=>f j &&& g j) N:= by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and,enc_bit b N hb f hf,enc_bit b N hb g hg,enc_bit b N hb (fun j=>f j&&&g j) (fun j hj=> (Nat.and_le_left).trans_lt (hf j hj))]
  split <;> simp [Nat.testBit_and]
lemma and_high (x: ℕ) (hx:x<B): x &&& G=if G≤ x then G else 0:= by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi:i=L-1
  · subst i
    have he: Nat.testBit x (L-1)=decide (G≤ x):= by
      by_cases h:G≤ x
      · have hh:=Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i:=L-1) (n:=x) h hx
        simpa only [h,decide_true] using hh
      · have hh:=Nat.testBit_lt_two_pow (i:=L-1) (x:=x) (lt_of_not_ge h)
        simpa only [h,decide_false] using hh
    rw [he]; have hg: Nat.testBit G (L-1)=true:= by decide
    rw [hg]
    by_cases h:G≤ x
    · rw [if_pos h,hg]
      simp only [h,decide_true,Bool.and_true]
    · rw [if_neg h]
      simp only [h,decide_false,Bool.and_true,Nat.zero_testBit]
  · have hg: Nat.testBit G i=false:= by
      exact Nat.testBit_two_pow_of_ne (by omega: L-1≠i)
    rw [hg,Bool.and_false]
    split <;> simp[hg]
lemma enc_shift_guard (N:ℕ) (f:ℕ→ℕ): enc B (fun j=>G*f j) N >>> (L-1)=enc B f N:= by
  rw [enc_mul,Nat.shiftRight_eq_div_pow]
  exact Nat.mul_div_cancel_left _ Gpos
end Z18
namespace Z1
abbrev N₀: ℕ:= 34189857569982621
abbrev cut: ℕ:= 37163
noncomputable def a (r: ℕ → ℕ) (n: ℕ): ℤ:= by
  classical
  exact if h: ∃ m,r m = n then (Nat.find h: ℤ) else -1
theorem inverse_of_growth (r: ℕ → ℕ)
    (early: ∀ m < cut,r m ≤ N₀)
    (first: N₀ < r cut)
    (grow: ∀ m ≥ cut,r m < r (m+1)):
    (∀ n: ℕ,N₀ < n → a r n = -1 ∨ 37163 ≤ a r n) ∧
    (∀ m: ℕ,37163 ≤ m → ∃ n: ℕ,N₀ < n ∧ a r n = m) ∧
    (∀ n n': ℕ,N₀ < n → n < n' → a r n ≠ -1 → a r n' ≠ -1 → a r n < a r n'):= by
  classical
  have mono: ∀ x y: ℕ,cut ≤ x → x < y → r x < r y:= by
    intro x y hx hxy
    induction y with
    | zero => omega
    | succ y ih =>
      by_cases he: x = y
      · subst y
        exact grow x hx
      · have hxy': x < y:= by omega
        exact (ih hxy').trans (grow y (by omega))
  have late: ∀ x,cut ≤ x → N₀ < r x:= by
    intro x hx
    rcases eq_or_lt_of_le hx with he | hl
    · simpa [← he] using first
    · exact first.trans (mono cut x le_rfl hl)
  have minlate: ∀ n (h: ∃ m,r m = n),N₀ < n → cut ≤ Nat.find h:= by
    intro n h hn
    by_contra! hl
    exact (not_lt_of_ge (early _ hl)) ((Nat.find_spec h).symm ▸ hn)
  refine ⟨?_,?_,?_⟩
  · intro n hn
    unfold a
    split
    next h =>
      right
      exact_mod_cast minlate n h hn
    next => exact Or.inl rfl
  · intro m hm
    have hm': cut ≤ m:= hm
    have h: ∃ x,r x = r m:= ⟨m,rfl⟩
    refine ⟨r m,late m hm',?_⟩
    simp only [a,dif_pos h]
    have hle: Nat.find h ≤ m:= Nat.find_min' h rfl
    have hc: cut ≤ Nat.find h:= minlate _ h (late m hm')
    have heq: Nat.find h = m:= by
      by_contra! hne
      have hlt: Nat.find h < m:= by omega
      have ht:= mono _ _ hc hlt
      exact (ne_of_lt ht) (Nat.find_spec h)
    exact_mod_cast heq
  · intro n n' hn hnn ha hb
    have h: ∃ m,r m = n:= by
      by_contra! hnex
      exact ha (by simp [a,hnex])
    have h': ∃ m,r m = n':= by
      by_contra! hnex
      exact hb (by simp [a,hnex])
    simp only [a,dif_pos h,dif_pos h']
    have hc:= minlate n h hn
    have hc':= minlate n' h' (hn.trans hnn)
    have hlt: Nat.find h < Nat.find h':= by
      by_contra! hge
      rcases eq_or_lt_of_le hge with he | hl
      · have hs:= Nat.find_spec h
        have hs':= Nat.find_spec h'
        rw [he,hs] at hs'
        omega
      · have ht:= mono _ _ hc' hl
        rw [Nat.find_spec h',Nat.find_spec h] at ht
        omega
    exact_mod_cast hlt
end Z1
namespace Z17
open Finset
def cnt (K m: ℕ): ℕ:=
  ((Icc 1 K).powerset.filter (fun S => ∑ k ∈ S,k^2 = m)).card
def r (m: ℕ): ℕ:= cnt m m
lemma entry_le_total {S: Finset ℕ} {m k: ℕ}
    (hs: ∑ x ∈ S,x^2 = m) (hk: k ∈ S): k^2 ≤ m:= by
  rw [← hs]
  exact Finset.single_le_sum (f:= fun x: ℕ => x^2) (fun _ _ => Nat.zero_le _) hk
theorem eq_count (K m: ℕ) (hm: m < (K+1)^2): r m = cnt K m:= by
  unfold r cnt
  apply congrArg Finset.card
  ext S
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨hS,hs⟩
    refine ⟨?_,hs⟩
    intro k hk
    have h1:= (mem_Icc.mp (hS hk)).1
    have h2:= entry_le_total hs hk
    have h3: k ≤ K:= by
      by_contra! h
      have h4: K+1 ≤ k:= by omega
      have h5:= Nat.pow_le_pow_left h4 2
      omega
    exact mem_Icc.mpr ⟨h1,h3⟩
  · rintro ⟨hS,hs⟩
    refine ⟨?_,hs⟩
    intro k hk
    have h1:= (mem_Icc.mp (hS hk)).1
    have h2:= entry_le_total hs hk
    have h3: k ≤ k^2:= by
      calc
        k = k*1:= by simp
        _ ≤ k*k:= Nat.mul_le_mul_left k h1
        _ = k^2:= by ring
    exact mem_Icc.mpr ⟨h1,h3.trans h2⟩
end Z17
namespace Z2p
open Finset Z17
def allowed: Finset ℕ:= Icc 1 316
def w (k: ℕ): ℕ:= (k/50)^2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 500000 in
lemma totalWeight: (∑ k ∈ allowed,w k)=3362:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 500000 in
lemma productBound: (∏ k ∈ allowed,(1+2^(w k): ℕ))<2^3445:= by decide +kernel
lemma w_bound (k: ℕ): 2500*w k≤ k^2:= by
  unfold w
  have h: 50*(k/50)≤ k:= by simpa [Nat.mul_comm] using Nat.div_mul_le_self k 50
  calc
    2500*(k/50)^2 = (50*(k/50))^2:= by ring
    _≤ k^2:= Nat.pow_le_pow_left h 2
lemma sum_bound (S: Finset ℕ) (m: ℕ) (hm: m≤ 100000) (hs: ∑ k∈S,k^2=m):
    ∑ k∈S,w k≤ 40:= by
  have h: 2500*(∑ k∈S,w k) ≤ m:= by
    rw [Finset.mul_sum,←hs]
    exact Finset.sum_le_sum (fun k _=>w_bound k)
  omega
set_option maxHeartbeats 500000 in
theorem count_no_carry (m: ℕ) (hm: m≤ 100000): cnt 316 m<2^123:= by
  let S:= allowed.powerset.filter (fun t=>∑ k∈t,k^2=m)
  have hterm: ∀ t∈S,2^3322≤∏ k∈allowed\t,(2:ℕ)^(w k):= by
    intro t ht
    have h:= mem_filter.mp ht
    have hsub: t⊆allowed:= mem_powerset.mp h.1
    have hsum:= sum_bound t m hm h.2
    have htotal:= Finset.sum_sdiff hsub (f:=w)
    rw [totalWeight] at htotal
    have hcomp: 3322≤∑ k∈allowed\t,w k:= by omega
    rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right (by decide) hcomp
  have h1: S.card*(2:ℕ)^3322≤∑ t∈S,∏ k∈allowed\t,(2:ℕ)^(w k):= by
    rw [←Finset.sum_const_nat (s:=S) (f:=fun _=>(2:ℕ)^3322) (fun _ _=>rfl)]
    exact Finset.sum_le_sum hterm
  have h2: (∑ t∈S,∏ k∈allowed\t,(2:ℕ)^(w k)) ≤
      ∑ t∈allowed.powerset,∏ k∈allowed\t,(2:ℕ)^(w k):= by
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  have h3: (∑ t∈allowed.powerset,∏ k∈allowed\t,(2:ℕ)^(w k)) =
      ∏ k∈allowed,(1+(2:ℕ)^(w k)):= by
    rw [Finset.prod_add (fun _=>(1:ℕ)) (fun k=>(2:ℕ)^(w k))]
    simp
  have hf:= h1.trans_lt (h2.trans_lt (h3 ▸ productBound))
  by_contra! hh
  have hcard: (2:ℕ)^123≤ S.card:= hh
  have hmul:= Nat.mul_le_mul_right (2^3322) hcard
  rw [←pow_add] at hmul
  exact (not_lt_of_ge hmul) hf
end Z2p
namespace Z2b
open Finset Z17 Zo
lemma mask_eq (n: ℕ): Z1n.mask n=2^n-1:= by simp[Z1n.mask,Nat.shiftLeft_eq]
lemma pack_succ (b N K: ℕ):
    Z1n.pack b N (K+1) =
    (Z1n.pack b N K*(1+(2^b)^((K+1)^2)))%((2^b)^(N+1)):= by
  unfold Z1n.pack
  rw [List.range_succ,List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil,Nat.shiftLeft_eq,mask_eq,Nat.and_two_pow_sub_one_eq_mod,←pow_mul]
  congr 1
  ring
theorem pack_product (b N K: ℕ) (hb: 0<b): Z1n.pack b N K=
    (∏ k∈Icc 1 K,(1+(2^b)^(k^2)))%((2^b)^(N+1)):= by
  induction K with
  | zero =>
    have hB: 2≤(2:ℕ)^b:= by simpa using Nat.pow_le_pow_right (by decide: 0<2) (show 1≤ b by omega)
    have hp: 2≤((2:ℕ)^b)^(N+1):= by
      have h:= Nat.pow_le_pow_right (show 0<(2:ℕ)^b by positivity) (show 1≤ N+1 by omega)
      exact hB.trans (by simpa using h)
    have hm: 1%((2:ℕ)^b)^(N+1)=1:= Nat.mod_eq_of_lt (by omega)
    simp [Z1n.pack,hm]
  | succ K ih =>
    rw [pack_succ,ih,Finset.prod_Icc_succ_top (by omega: 1≤ K+1)]
    rw [Nat.mul_comm (_ % _) _,Nat.mul_mod_mod,Nat.mul_comm]
lemma sum_prod (B K: ℕ): (∏ k∈Icc 1 K,(1+B^(k^2)))=
    ∑ S∈(Icc 1 K).powerset,B^(∑ k∈S,k^2):= by
  rw [Finset.prod_one_add]
  apply sum_congr rfl
  intro S hS
  rw [Finset.prod_pow_eq_pow_sum]
lemma trunc_sum (B K N: ℕ):
    (∑ S∈((Icc 1 K).powerset.filter (fun S=>∑ k∈S,k^2<N)),B^(∑ k∈S,k^2))=
    enc B (cnt K) N:= by
  let s:= ((Icc 1 K).powerset.filter (fun S=>∑ k∈S,k^2<N))
  have hm: ∀ S∈s,(∑ k∈S,k^2)∈range N:= by
    intro S hS; exact mem_range.mpr (mem_filter.mp hS).2
  rw [←Finset.sum_fiberwise_of_maps_to (g:=fun S: Finset ℕ=>∑ k∈S,k^2) hm (fun S=>B^(∑ k∈S,k^2))]
  unfold enc
  apply sum_congr rfl
  intro j hj
  have he: s.filter (fun S=>∑ k∈S,k^2=j)=(Icc 1 K).powerset.filter (fun S=>∑ k∈S,k^2=j):= by
    ext S
    simp only [s,Finset.mem_filter]
    constructor
    · intro h; exact ⟨h.1.1,h.2⟩
    · intro h; exact ⟨⟨h.1,by rw [h.2]; exact mem_range.mp hj⟩,h.2⟩
  rw [he]
  have hsum: (∑ S∈(Icc 1 K).powerset.filter (fun S=>∑ k∈S,k^2=j),B^(∑ k∈S,k^2))=
      ((Icc 1 K).powerset.filter (fun S=>∑ k∈S,k^2=j)).card*B^j:= by
    apply Finset.sum_const_nat
    intro S hS; rw [(mem_filter.mp hS).2]
  exact hsum
theorem pack_enc (b N K: ℕ) (hb: 0<b) (h: ∀ j<N+1,cnt K j<2^b):
    Z1n.pack b N K=enc (2^b) (cnt K) (N+1):= by
  rw [pack_product b N K hb,sum_prod]
  let s:= (Icc 1 K).powerset
  let f:= fun S: Finset ℕ=>(2^b)^(∑ k∈S,k^2)
  have hs:= Finset.sum_filter_add_sum_filter_not s (fun S=>∑ k∈S,k^2<N+1) f
  change (∑ S∈s,f S)%((2^b)^(N+1))=enc (2^b) (cnt K) (N+1)
  rw [←hs]
  have ht:= trunc_sum (2^b) K (N+1)
  change (∑ S∈s.filter (fun S=>∑ k∈S,k^2<N+1),f S)=enc (2^b) (cnt K) (N+1) at ht
  rw [ht]
  have hd: (2^b)^(N+1) ∣ ∑ S∈s.filter (fun S=>¬ ∑ k∈S,k^2<N+1),f S:= by
    apply Finset.dvd_sum
    intro S hS
    exact Nat.pow_dvd_pow _ (by have hh:= (mem_filter.mp hS).2; omega)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (enc_lt _ (by positivity) _ _ h)
end Z2b
namespace Z1l
open Finset Zo
lemma B_eq (b: ℕ) (hb: 0<b): (2:ℕ)^b=2*2^(b-1):= by
  conv_lhs => rw [show b=(b-1)+1 by omega,pow_succ]
  ring
lemma Hpos (b: ℕ): 0<(2:ℕ)^(b-1):= by positivity
lemma repunit_eq (b N: ℕ) (hb: 0<b):
    Z1n.repunit b N=enc (2^b) (fun _=>1) N:= by
  have hB: 1<(2:ℕ)^b:= by rw [B_eq b hb]; have h:=Hpos b; omega
  have hg:= geom_sum_mul_add ((2:ℕ)^b-1) N
  rw [Nat.sub_add_cancel hB.le] at hg
  have he: ((2:ℕ)^b)^N-1=(2^b-1)*enc (2^b) (fun _=>1) N:= by
    unfold enc
    simp only [one_mul]
    rw [mul_comm]
    omega
  unfold Z1n.repunit
  rw [Z2b.mask_eq,Z2b.mask_eq,pow_mul,he,Nat.mul_div_cancel_left _ (by omega)]
lemma bit_enc {b N j: ℕ} (hb: 0<b) (f: ℕ→ℕ)
    (hf: ∀ i<N,f i<2^b) (hj: j<N):
    Nat.testBit (enc (2^b) f N) (b*j+(b-1))=decide (2^(b-1)≤ f j):= by
  have hd:= digit (2^b) (by positivity) f N j hf hj
  rw [←pow_mul] at hd
  have hbit:= congrArg (fun x=>Nat.testBit x (b-1)) hd
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow] at hbit
  have hlt: b-1<b:= by omega
  simp [hlt,add_comm (b-1)] at hbit
  rw [hbit]
  by_cases hh: 2^(b-1)≤ f j
  · simp [hh,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hh (by rw [show b-1+1=b by omega]; exact hf j hj)]
  · simp [hh,Nat.testBit_lt_two_pow (lt_of_not_ge hh)]
lemma enc_pad (B: ℕ) (f: ℕ→ℕ) (N M: ℕ) (h: N≤ M):
    enc B (fun j=>if j<N then f j else 0) M=enc B f N:= by
  unfold enc
  have hsub: range N⊆range M:= range_mono h
  rw [←Finset.sum_subset hsub (f:=fun j=> (if j<N then f j else 0)*B^j)]
  · apply sum_congr rfl; intro j hj; simp [mem_range.mp hj]
  · intro j hj hn; simp [show ¬j<N by simpa [mem_range] using hn]
lemma enc_prefix (B: ℕ) (hB: 0<B) (f: ℕ→ℕ) (N M: ℕ) (h: N≤ M)
    (hf: ∀ j<N,f j<B): enc B f M % B^N=enc B f N:= by
  induction M with
  | zero =>
    have hn: N=0:= by omega
    subst N
    simp
  | succ M ih =>
    by_cases he: N=M+1
    · subst N; exact Nat.mod_eq_of_lt (enc_lt B hB f (M+1) hf)
    · have hNM: N≤ M:= by omega
      rw [enc_succ,Nat.add_mod,ih hNM]
      have hd: B^N∣f M*B^M:= dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ hNM) _
      rw [Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_eq_of_lt (enc_lt B hB f N hf)]
lemma enc_prev (B: ℕ) (hB: 0<B) (f: ℕ→ℕ) (N: ℕ) (hf: ∀ j<N,f j<B):
    (enc B f (N+1)*B)%B^(N+1)=enc B (fun j=>if j=0 then 0 else f (j-1)) (N+1):= by
  have he: enc B (fun j=>if j=0 then 0 else f (j-1)) (N+1)=B*enc B f N:= by
    rw [enc_shift]
    simp
  rw [he,enc_succ,add_mul,Nat.add_mod]
  have hd: B^(N+1) ∣ f N*B^N*B:= by rw [mul_assoc,←pow_succ]; exact dvd_mul_left _ _
  rw [Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
  have hp: enc B f N*B<B^(N+1):= by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right (enc_lt B hB f N hf) hB
  rw [Nat.mod_eq_of_lt hp,mul_comm]
end Z1l
namespace Z1l
open Finset Zo Z2b
lemma enc_guard (b N: ℕ) (hb: 0<b):
    (Z1n.repunit b N <<< (b-1)) = enc (2^b) (fun _=>2^(b-1)) N:= by
  rw [Nat.shiftLeft_eq,repunit_eq b N hb,mul_comm,←enc_mul]
  simp
lemma guard_target (b N start: ℕ) (hb:0<b) (hs:start≤ N):
    enc (2^b) (fun _=>2^(b-1)) N-enc (2^b) (fun _=>2^(b-1)) start =
    enc (2^b) (fun j=>if j<start then 0 else 2^(b-1)) N:= by
  rw [←enc_pad (2^b) (fun _=>2^(b-1)) start N hs]
  rw [enc_sub _ _ _ _ (fun j hj=>by split <;> simp)]
  unfold enc
  apply sum_congr rfl; intro j hj; by_cases h:j<start <;> simp[h]
set_option maxHeartbeats 500000 in
lemma strict_guard (b N start: ℕ) (f: ℕ→ℕ) (hb:0<b) (hs:start≤ N+1)
    (hf: ∀ j<N+1,f j<2^(b-1))
    (hc: let p:=enc (2^b) f (N+1); let prev:= (p*(2^b)) % (2^b)^(N+1);
      let guard:=enc (2^b) (fun _=>2^(b-1)) (N+1);
      let target:=guard-enc (2^b) (fun _=>2^(b-1)) start;
      (p+guard-prev-enc (2^b) (fun _=>1) (N+1)) &&& target=target)
    (j: ℕ) (hj:0<j) (hjs:start≤ j) (hjN:j<N+1): f (j-1)<f j:= by
  let B: ℕ:= 2^b
  let H: ℕ:= 2^(b-1)
  have hBH:B=2*H:= B_eq b hb
  have hH: 0<H:= Hpos b
  let g:= fun i=> if i=0 then 0 else f (i-1)
  have hg: ∀ i<N+1,g i<H:= by
    intro i hi; by_cases h:i=0; simp [g,h,hH]; simp only [g,h,if_false]; exact hf (i-1) (by omega)
  let d:= fun i=> f i+H-g i-1
  have hd: ∀ i<N+1,d i<B:= by intro i hi; dsimp[d]; have h:=hf i hi; omega
  let t:= fun i=>if i<start then 0 else H
  have ht: ∀ i<N+1,t i<B:= by intro i hi; dsimp[t]; split <;> omega
  have hp:= enc_prev B (by positivity) f N (fun i hi=>by have h:=hf i (by omega: i<N+1); omega)
  change (enc B f (N+1)+enc B (fun _=>H) (N+1)-enc B f (N+1)*B%B^(N+1)-enc B (fun _=>1) (N+1)) &&&
      (enc B (fun _=>H) (N+1)-enc B (fun _=>H) start)=_ at hc
  rw [hp,guard_target b N.succ start hb hs,←enc_add] at hc
  have hsub1: ∀ i<N+1,g i≤ f i+H:= by intro i hi; have h:=hg i hi; omega
  rw [enc_sub _ _ _ _ hsub1] at hc
  have hsub2: ∀ i<N+1,1≤ f i+H-g i:= by intro i hi; have h:=hg i hi; omega
  rw [enc_sub _ _ _ _ hsub2] at hc
  change enc B d (N+1) &&& enc B t (N+1)=enc B t (N+1) at hc
  have hh:=congrArg (fun x=>Nat.testBit x (b*j+(b-1))) hc
  rw [Nat.testBit_land,bit_enc hb d hd hjN,bit_enc hb t ht hjN] at hh
  have htrue: decide (2^(b-1)≤ t j)=true:= by simp[t,H,Nat.not_lt.mpr hjs]
  rw [htrue,Bool.and_true] at hh
  have hh':= of_decide_eq_true hh
  dsimp[d,g] at hh'
  rw [if_neg (by omega: j≠0)] at hh'
  change H≤ f j+H-f (j-1)-1 at hh'
  have hg':= hf (j-1) (by omega: j-1<N+1)
  omega
lemma early_guard (b stop lim: ℕ) (f: ℕ→ℕ) (hb:0<b)
    (hf: ∀ j<stop,f j<2^(b-1)) (hl: lim<2^(b-1))
    (hc: (enc (2^b) (fun _=>2^(b-1)) stop+lim*enc (2^b) (fun _=>1) stop-enc (2^b) f stop) &&&
      enc (2^b) (fun _=>2^(b-1)) stop = enc (2^b) (fun _=>2^(b-1)) stop)
    (j: ℕ) (hj:j<stop): f j≤ lim:= by
  let B:ℕ:=2^b; let H:ℕ:=2^(b-1)
  have hBH:B=2*H:= B_eq b hb
  have hH:0<H:=Hpos b
  let d:= fun i=>H+lim-f i
  have hd: ∀ i<stop,d i<B:= by intro i hi; dsimp[d]; omega
  have ht: ∀ i<stop,(fun _: ℕ=>H) i<B:= by intro i hi; change H<B; omega
  have hs: ∀ i<stop,f i≤ H+lim*1:= by intro i hi; have h:=hf i hi; simp; omega
  rw [←enc_mul,←enc_add,enc_sub _ _ _ _ hs] at hc
  have he: (fun j: ℕ=>H+lim*1-f j)=d:= by funext j; simp[d]
  rw [he] at hc
  have hh:=congrArg (fun x=>Nat.testBit x (b*j+(b-1))) hc
  rw [Nat.testBit_land,bit_enc hb d hd hj,bit_enc hb (fun _=>H) ht hj] at hh
  simp [H] at hh
  change H≤ H+lim-f j at hh
  omega
end Z1l
namespace Z10
open Z17 Zo Z2b Z1l
lemma strict_bridge (b N K start: ℕ) (f: ℕ→ℕ) (hb:0<b) (hs:start≤ N+1)
    (hf: ∀ j<N+1,f j<2^(b-1))
    (hp: Z1n.pack b N K=enc (2^b) f (N+1))
    (hc: Z1n.strictCheck b N K start=true)
    (j: ℕ) (hj:0<j) (hjs:start≤ j) (hjN:j<N+1): f (j-1)<f j:= by
  simp only [Z1n.strictCheck] at hc
  rw [hp,enc_guard b (N+1) hb,enc_guard b start hb,repunit_eq b (N+1) hb,
    Nat.shiftLeft_eq,mask_eq,Nat.and_two_pow_sub_one_eq_mod,pow_mul] at hc
  exact strict_guard b N start f hb hs hf (beq_iff_eq.mp hc) j hj hjs hjN
lemma early_bridge (b N K stop lim: ℕ) (f: ℕ→ℕ) (hb:0<b) (hs:stop≤ N+1)
    (hf: ∀ j<N+1,f j<2^(b-1)) (hl:lim<2^(b-1))
    (hp: Z1n.pack b N K=enc (2^b) f (N+1))
    (hc: Z1n.earlyCheck b N K stop lim=true)
    (j: ℕ) (hj:j<stop): f j≤ lim:= by
  simp only [Z1n.earlyCheck] at hc
  rw [hp,mask_eq,Nat.and_two_pow_sub_one_eq_mod,pow_mul] at hc
  have hsmall: ∀ j<stop,f j<2^b:= by
    intro j hj; have h:=hf j (hj.trans_le hs); rw [B_eq b hb]; have hh:=Hpos b; omega
  rw [enc_prefix _ (by positivity) f stop (N+1) hs hsmall] at hc
  rw [enc_guard b stop hb,repunit_eq b stop hb] at hc
  exact early_guard b stop lim f hb (fun j hj=>hf j (hj.trans_le hs)) hl (beq_iff_eq.mp hc) j hj
lemma digit_bridge (b N K j: ℕ) (f: ℕ→ℕ) (hb:0<b) (hj:j<N+1)
    (hf: ∀ i<N+1,f i<2^b)
    (hp: Z1n.pack b N K=enc (2^b) f (N+1)):
    Z1n.getDigit b N K j=f j:= by
  unfold Z1n.getDigit
  rw [hp,Nat.shiftRight_eq_div_pow,mask_eq,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  exact digit _ (by positivity) f (N+1) j hf hj
abbrev f: ℕ→ℕ:= cnt 316
lemma fsmall (i: ℕ) (hi:i<100001): f i<2^127:= by
  have h:=Z2p.count_no_carry i (by omega)
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
lemma hp100k: Z1n.pack 128 100000 316=enc (2^128) f 100001:=
  pack_enc 128 100000 316 (by decide) (fun i hi=>(fsmall i hi).trans_le (Nat.pow_le_pow_right (by decide) (by decide)))
lemma r_eq_f (j: ℕ) (h:j≤ 100000): r j=f j:= eq_count 316 j (by omega)
theorem finite_strict (j: ℕ) (hj: 37163≤ j) (hN: j≤ 100000): r (j-1)<r j:= by
  have h:= strict_bridge 128 100000 316 37163 f (by decide) (by decide) fsmall hp100k Z1n.strict100k j (by omega) hj (by omega)
  simpa only [r_eq_f j hN,r_eq_f (j-1) (by omega)] using h
theorem finite_early (j: ℕ) (hj:j<37163): r j≤ 34189857569982621:= by
  have h:=early_bridge 128 100000 316 37163 34189857569982621 f (by decide) (by decide) fsmall (by decide) hp100k Z1n.earlyMax100k j hj
  simpa only [r_eq_f j (by omega)] using h
theorem finite_first: r 37163=34194598301334385:= by
  have h:=digit_bridge 128 100000 316 37163 f (by decide) (by decide)
    (fun i hi=>(fsmall i hi).trans_le (Nat.pow_le_pow_right (by decide) (by decide))) hp100k
  rw [r_eq_f 37163 (by decide)]
  exact h.symm.trans Z1n.first100k
end Z10
namespace Z1m
open Finset Complex Real MeasureTheory
open scoped Interval
noncomputable section
def E (θ: ℝ): ℂ:= Complex.exp ((θ:ℂ)*I)
lemma E_add (x y: ℝ): E (x+y)=E x*E y:= by unfold E; push_cast; rw [add_mul,Complex.exp_add]
lemma E_sub (x y: ℝ): E (x-y)=E x*E (-y):= by rw [sub_eq_add_neg,E_add]
lemma E_cont: Continuous E:= by unfold E; fun_prop
lemma orthogonal (k: ℤ): (∫ θ in -Real.pi..Real.pi,E (k*θ)) = if k=0 then (2*Real.pi:ℂ) else 0:= by
  by_cases h:k=0
  · subst k; simp [E]; norm_num; ring
  · simp only [h,if_false]
    have hc: (k:ℂ)*I≠0:= mul_ne_zero (by exact_mod_cast h) I_ne_zero
    have he: (fun θ: ℝ=>E ((k:ℝ)*θ)) = fun θ:ℝ=>Complex.exp (((k:ℂ)*I)*θ):= by
      funext θ; unfold E; push_cast; ring_nf
    rw [he,integral_exp_mul_complex hc]
    have hp: Complex.exp (((k:ℂ)*I)*(Real.pi:ℂ))=Complex.exp (((k:ℂ)*I)*(-(Real.pi:ℂ))):= by
      have harg: ((k:ℂ)*I)*(Real.pi:ℂ)=((k:ℂ)*I)*(-(Real.pi:ℂ))+(k:ℂ)*(2*Real.pi*I):= by ring
      rw [harg,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
    rw [show ((↑(-Real.pi:ℝ)):ℂ)=-(Real.pi:ℂ) by push_cast; rfl,hp,sub_self,zero_div]
def sumSq (S: Finset ℕ): ℕ:= ∑ k∈S,k^2
def cnt (S: Finset ℕ) (m: ℕ): ℕ:= (S.powerset.filter (fun t=>sumSq t=m)).card
def F (S: Finset ℕ) (r θ: ℝ): ℂ:= ∏ k∈S,(1+(r:ℂ)^(k^2)*E ((k:ℝ)^2*θ))
def coeffTerm (S: Finset ℕ) (r: ℝ) (n: ℕ) (θ: ℝ): ℂ:= F S r θ * E (-(n:ℝ)*θ)
lemma F_cont (S: Finset ℕ) (r: ℝ): Continuous (F S r):= by unfold F E; fun_prop
lemma term_cont (S: Finset ℕ) (r: ℝ) (n: ℕ): Continuous (coeffTerm S r n):= by unfold coeffTerm; exact (F_cont S r).mul (E_cont.comp (by fun_prop))
lemma prod_E_sum (S: Finset ℕ) (θ: ℝ):
    (∏ k∈S,E ((k:ℝ)^2*θ))=E ((sumSq S:ℝ)*θ):= by
  classical
  unfold E sumSq
  rw [←Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul]
lemma F_expand (S: Finset ℕ) (r θ: ℝ): F S r θ=
    ∑ t∈S.powerset,(r:ℂ)^(sumSq t)*E ((sumSq t:ℝ)*θ):= by
  unfold F
  rw [Finset.prod_one_add]
  apply sum_congr rfl
  intro t ht
  rw [Finset.prod_mul_distrib,prod_E_sum,Finset.prod_pow_eq_pow_sum]
  rfl
set_option maxHeartbeats 500000 in
lemma coeff_integral (S: Finset ℕ) (r: ℝ) (n: ℕ):
    (∫ θ in -Real.pi..Real.pi,coeffTerm S r n θ)= (2*Real.pi:ℂ)*(r:ℂ)^n*(cnt S n:ℂ):= by
  classical
  have he (θ:ℝ): coeffTerm S r n θ=∑ t∈S.powerset,(r:ℂ)^(sumSq t)*E (((sumSq t:ℤ)-(n:ℤ))*θ):= by
    unfold coeffTerm
    rw [F_expand,Finset.sum_mul]
    apply sum_congr rfl; intro t ht
    rw [mul_assoc,←E_add]; push_cast; congr 2; ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i hi=> (show Continuous (fun θ:ℝ=>(r:ℂ)^(sumSq i)*E (((sumSq i:ℤ)-(n:ℤ))*θ)) by unfold E; fun_prop).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  have hor (t: Finset ℕ): (∫ θ in -Real.pi..Real.pi,E ((((sumSq t:ℤ):ℝ)-((n:ℤ):ℝ))*θ)) =
      if (sumSq t:ℤ)-(n:ℤ)=0 then (2*Real.pi:ℂ) else 0:= by
    simpa only [Int.cast_sub] using orthogonal ((sumSq t:ℤ)-(n:ℤ))
  simp_rw [hor]
  have hz (t: Finset ℕ): ((sumSq t:ℤ)-(n:ℤ)=0) ↔ sumSq t=n:= by omega
  simp_rw [hz,mul_ite,mul_zero,←Finset.sum_filter]
  have hsum: (∑ t∈S.powerset.filter (fun t=>sumSq t=n),(r:ℂ)^(sumSq t)*(2*Real.pi:ℂ))=
      ∑ t∈S.powerset.filter (fun t=>sumSq t=n),(r:ℂ)^n*(2*Real.pi:ℂ):= by
    apply sum_congr rfl; intro t ht; rw [(mem_filter.mp ht).2]
  rw [hsum]
  simp [cnt]
  ring
end
end Z1m
namespace Z1s
open Finset Real Complex Z1m
noncomputable section
def centered (p x: ℝ): ℂ:= ((1-p:ℝ):ℂ)*E (-p*x)+(p:ℂ)*E ((1-p)*x)
lemma E_norm (x: ℝ): ‖E x‖=1:= Complex.norm_exp_ofReal_mul_I x
lemma E_re (x: ℝ): (E x).re=Real.cos x:= by simp [E,Complex.exp_mul_I,←Complex.ofReal_cos]
lemma E_im (x: ℝ): (E x).im=Real.sin x:= by simp [E,Complex.exp_mul_I,←Complex.ofReal_sin]
lemma centered_re (p x: ℝ): (centered p x).re=(1-p)*Real.cos (-p*x)+p*Real.cos ((1-p)*x):= by
  simp [centered,Complex.mul_re,E_re]
lemma centered_im (p x: ℝ): (centered p x).im=(1-p)*Real.sin (-p*x)+p*Real.sin ((1-p)*x):= by
  simp [centered,Complex.mul_im,E_im]
lemma centered_norm (p x: ℝ) (hp:0≤ p) (hp':p≤1): ‖centered p x‖≤1:= by
  unfold centered
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,E_norm,E_norm,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith: 0≤1-p),abs_of_nonneg hp]
  ring_nf; norm_num
lemma centered_real_lower (p x: ℝ) (hp:0≤ p) (hp':p≤1):
    1-p*x^2/2≤(centered p x).re:= by
  rw [centered_re]
  have h1:= mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=-p*x)) (by linarith: 0≤1-p)
  have h2:= mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=(1-p)*x)) hp
  have h3: 0≤ p^2*x^2:= by positivity
  nlinarith only [h1,h2,h3]
set_option maxHeartbeats 500000 in
lemma centered_im_upper (p x: ℝ) (hp:0≤ p) (hp':p≤1):
    |(centered p x).im|≤ p*|x|^3/6:= by
  rw [centered_im]
  have he: (1-p)*Real.sin (-p*x)+p*Real.sin ((1-p)*x)=
      (1-p)*(Real.sin (-p*x)-(-p*x))+p*(Real.sin ((1-p)*x)-(1-p)*x):= by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith: 0≤1-p),abs_of_nonneg hp]
  have h1:= (Real.abs_sub_sin_le (-p*x))
  rw [abs_sub_comm] at h1
  have h2:= Real.abs_sub_sin_le ((1-p)*x)
  rw [abs_sub_comm] at h2
  have hh:= add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith: 0≤1-p)) (mul_le_mul_of_nonneg_left h2 hp)
  apply hh.trans
  rw [abs_mul,abs_neg,abs_of_nonneg hp,abs_mul,abs_of_nonneg (by linarith: 0≤1-p)]
  have hsq: p^2+(1-p)^2≤1:= by nlinarith [mul_nonneg hp (show 0≤1-p by linarith)]
  have hcoef: p*(1-p)*(p^2+(1-p)^2)≤ p:= by
    calc
      _≤ p*(1-p)*1:= mul_le_mul_of_nonneg_left hsq (by positivity)
      _≤ p:= by nlinarith [sq_nonneg p]
  have hmul:= mul_le_mul_of_nonneg_right hcoef (show 0≤|x|^3/6 by positivity)
  nlinarith only [hmul]
lemma centered_raw (p x: ℝ): centered p x=E (-p*x)*(((1-p:ℝ):ℂ)+(p:ℂ)*E x):= by
  unfold centered
  rw [show (1-p)*x=(-p*x)+x by ring,E_add]
  ring
lemma centered_sq (p x: ℝ): ‖centered p x‖^2=1-4*p*(1-p)*Real.sin (x/2)^2:= by
  rw [centered_raw,norm_mul,E_norm,one_mul,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,E_re,E_im]
  have hsin:= Real.sin_sq_add_cos_sq x
  have hcos:= Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at hcos
  have hc: Real.cos x=1-2*Real.sin (x/2)^2:= by nlinarith [Real.sin_sq_add_cos_sq (x/2)]
  linear_combination p^2*hsin + 2*p*(1-p)*hc
lemma unit_re (z: ℂ) (hz:‖z‖=1): z.re=1-‖z-1‖^2/2:= by
  have h: Complex.normSq z=1:= by rw [Complex.normSq_eq_norm_sq,hz]; norm_num
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at *
  simp [Complex.sub_re,Complex.sub_im] at *
  nlinarith only [h]
lemma unit_dist (z: ℂ) (hz:‖z‖=1) (hr:3/4≤ z.re): ‖z-1‖≤1.1*|z.im|:= by
  have h: z.re^2+z.im^2=1:= by
    have hh: Complex.normSq z=1:= by rw [Complex.normSq_eq_norm_sq,hz]; norm_num
    simpa [Complex.normSq_apply,pow_two] using hh
  have hR: z.re≤1:= by simpa [hz] using Complex.re_le_norm z
  have hA: 0≤1-z.re:= by linarith
  have hB:= mul_le_mul_of_nonneg_left (show (1.75:ℝ)≤1+z.re by linarith) hA
  have hC: ‖z-1‖^2≤1.21*|z.im|^2:= by
    have hD:= unit_re z hz
    rw [sq_abs]
    nlinarith only [h,hB,hD,sq_nonneg z.im]
  nlinarith [norm_nonneg (z-1),abs_nonneg z.im]
lemma prod_dist (S: Finset ℕ) (z: ℕ→ℂ) (h: ∀ i∈S,‖z i‖≤1):
    ‖(∏ i∈S,z i)-1‖≤∑ i∈S,‖z i-1‖:= by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha':= h a (mem_insert_self _ _)
    have hs:= ih (fun i hi=>h i (mem_insert_of_mem hi))
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    have he: z a*(∏ i∈s,z i)-1=z a*((∏ i∈s,z i)-1)+(z a-1):= by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have hh:= mul_le_mul_of_nonneg_right ha' (norm_nonneg ((∏ i∈s,z i)-1))
    linarith
end
end Z1s
namespace Zn
open Finset Complex Real MeasureTheory Z1m
open scoped Interval
noncomputable section
def differ (S: Finset ℕ) (r: ℝ) (n: ℕ) (θ: ℝ): ℂ:=
    (1-(r:ℂ)*E θ)*coeffTerm S r n θ
lemma differ_cont (S: Finset ℕ) (r: ℝ) (n: ℕ): Continuous (differ S r n):= by
  unfold differ
  exact (continuous_const.sub (continuous_const.mul E_cont)).mul (term_cont S r n)
lemma differ_eq (S: Finset ℕ) (r θ: ℝ) (n: ℕ) (hn:0<n):
    differ S r n θ=coeffTerm S r n θ-(r:ℂ)*coeffTerm S r (n-1) θ:= by
  unfold differ coeffTerm
  have h: E θ*E (-(n:ℝ)*θ)=E (-((n-1:ℕ):ℝ)*θ):= by
    rw [←E_add]; congr 1; rw [Nat.cast_sub (by omega: 1≤ n)]; push_cast; ring
  rw [←h]; ring
lemma diff_integral (S: Finset ℕ) (r: ℝ) (n: ℕ) (hn:0<n):
    (∫ θ in -Real.pi..Real.pi,differ S r n θ)=
      ((2*Real.pi*r^n*((cnt S n:ℝ)-cnt S (n-1)):ℝ):ℂ):= by
  simp_rw [differ_eq S r _ n hn]
  rw [intervalIntegral.integral_sub (f:=fun θ=>coeffTerm S r n θ) (g:=fun θ=>(r:ℂ)*coeffTerm S r (n-1) θ) ((term_cont S r n).intervalIntegrable _ _)
    ((continuous_const.mul (term_cont S r (n-1))).intervalIntegrable _ _),intervalIntegral.integral_const_mul,coeff_integral,coeff_integral]
  push_cast
  have hr: (r:ℂ)^(n-1)*(r:ℂ)=(r:ℂ)^n:= by rw [←pow_succ,show n-1+1=n by omega]
  calc
    _ = 2*Real.pi*(r:ℂ)^n*(cnt S n:ℂ)-2*Real.pi*((r:ℂ)^(n-1)*(r:ℂ))*(cnt S (n-1):ℂ):= by ring
    _ = _:= by rw [hr]; ring
lemma strict_from_integral (S: Finset ℕ) (r: ℝ) (n: ℕ) (hn:0<n) (hr:0<r)
    (h: 0<∫ θ in -Real.pi..Real.pi,(differ S r n θ).re): cnt S (n-1)<cnt S n:= by
  have hi: IntervalIntegrable (differ S r n) volume (-Real.pi) Real.pi:= (differ_cont S r n).intervalIntegrable _ _
  have hreal:= intervalIntegral.intervalIntegral_re (𝕜:=ℂ) (μ:=volume) hi
  change (∫ θ in -Real.pi..Real.pi,(differ S r n θ).re)=(∫ θ in -Real.pi..Real.pi,differ S r n θ).re at hreal
  rw [hreal,diff_integral S r n hn,Complex.ofReal_re] at h
  have hh: (0:ℝ)<2*Real.pi*r^n:= by positivity
  exact_mod_cast sub_pos.mp ((mul_pos_iff_of_pos_left hh).mp h)
end
end Zn
namespace Z2j
open Finset Real Set
noncomputable section
def p (M: ℝ) (k: ℕ): ℝ:= 1/(1+Real.exp ((k:ℝ)^2/M^2))
def r (M: ℝ): ℝ:= Real.exp (-1/M^2)
def mean (M: ℝ) (K: ℕ): ℝ:= ∑ k∈Icc 1 K,p M k*(k:ℝ)^2
lemma p_pos (M: ℝ) (k: ℕ): 0<p M k:= by unfold p; positivity
lemma p_half (M: ℝ) (k: ℕ): p M k≤1/2:= by
  unfold p
  have hx: (0:ℝ)≤(k:ℝ)^2/M^2:= by positivity
  have he: 1≤ Real.exp ((k:ℝ)^2/M^2):= Real.one_le_exp hx
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)
lemma p_mono (M M': ℝ) (k: ℕ) (hM:0<M) (h: M≤ M'): p M k≤ p M' k:= by
  unfold p
  apply one_div_le_one_div_of_le (by positivity)
  apply add_le_add_right
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hM.le h 2)
lemma p_exp_upper (M: ℝ) (k: ℕ): p M k≤ Real.exp (-(k:ℝ)^2/M^2):= by
  unfold p
  have hh:=one_div_le_one_div_of_le (Real.exp_pos ((k:ℝ)^2/M^2)) (show Real.exp ((k:ℝ)^2/M^2)≤1+Real.exp ((k:ℝ)^2/M^2) by linarith)
  calc
    _ ≤ 1/Real.exp ((k:ℝ)^2/M^2):= hh
    _ = _:= by rw [one_div,←Real.exp_neg]; congr 1; ring
lemma pvar_lower (M: ℝ) (k: ℕ): Real.exp (-(k:ℝ)^2/M^2)/4≤ p M k*(1-p M k):= by
  let x:=Real.exp ((k:ℝ)^2/M^2)
  have hx: 1≤ x:= Real.one_le_exp (by positivity)
  have hx0: 0<x:= by linarith
  have h: Real.exp (-(k:ℝ)^2/M^2)=1/x:= by dsimp[x]; rw [one_div,←Real.exp_neg]; congr 1; ring
  rw [h]; unfold p; change (1/x)/4≤(1/(1+x))*(1-1/(1+x))
  have hsq: (1+x)^2≤(2*x)^2:= pow_le_pow_left₀ (by positivity) (by linarith) 2
  apply (div_le_iff₀ (by norm_num: (0:ℝ)<4)).mpr
  apply (div_le_iff₀ hx0).mpr
  have he: (1/(1+x)*(1-1/(1+x)))*4*x=4*x^2/(1+x)^2:= by field_simp; ring
  rw [he]; apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hsq]
lemma pvar_mono (M M': ℝ) (k: ℕ) (hM:0<M) (h:M≤ M'):
    p M k*(1-p M k)≤ p M' k*(1-p M' k):= by
  have hh:=p_mono M M' k hM h
  have h1:=p_half M k; have h2:=p_half M' k
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤1-p M k-p M' k by linarith)]
lemma mean_cont (K: ℕ): ContinuousOn (fun M=>mean M K) (Ioi 0):= by
  unfold mean p
  apply continuousOn_finset_sum
  intro k hk
  apply ContinuousOn.mul _ continuousOn_const
  apply ContinuousOn.div continuousOn_const _ (fun x hx=>by positivity)
  apply ContinuousOn.add continuousOn_const
  apply Real.continuous_exp.comp_continuousOn
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro x hx
  exact pow_ne_zero _ (ne_of_gt hx)
lemma saddle_exists (K n: ℕ) (L U: ℝ) (hL:0<L) (hLU:L≤ U)
    (hl:mean L K≤ n) (hu:(n:ℝ) ≤ mean U K): ∃ M∈Icc L U,mean M K=n:= by
  have hcont: ContinuousOn (fun M=>mean M K) (Icc L U):= (mean_cont K).mono (fun x hx=>hL.trans_le hx.1)
  exact intermediate_value_Icc hLU hcont ⟨hl,hu⟩
end
end Z2j
namespace Z2a
open Finset Complex Real Z1m Z1s Z2j Zn
open scoped Interval ComplexConjugate
noncomputable section
lemma r_pow (M: ℝ) (k: ℕ): r M^(k^2)=Real.exp (-(k:ℝ)^2/M^2):= by
  unfold r
  rw [←Real.exp_nat_mul]
  push_cast; congr 1; ring
lemma p_ratio (M: ℝ) (k: ℕ): p M k=r M^(k^2)/(1+r M^(k^2)):= by
  rw [r_pow]
  unfold p
  rw [show -(k:ℝ)^2/M^2=-((k:ℝ)^2/M^2) by ring,Real.exp_neg]
  have h: 0<Real.exp ((k:ℝ)^2/M^2):= Real.exp_pos _
  field_simp
  ring
lemma raw_ratio (M θ: ℝ) (k: ℕ):
    (1+(r M:ℂ)^(k^2)*E ((k:ℝ)^2*θ)) =
    ((1+r M^(k^2):ℝ):ℂ)*(((1-p M k:ℝ):ℂ)+(p M k:ℂ)*E ((k:ℝ)^2*θ)):= by
  rw [p_ratio]
  push_cast
  have h: (1+(r M:ℂ)^(k^2))≠0:= by
    have hp: (0:ℝ)<1+r M^(k^2):= by unfold r; positivity
    exact_mod_cast hp.ne'
  field_simp [h]
  ring
def raw (M θ: ℝ) (k: ℕ): ℂ:= ((1-p M k:ℝ):ℂ)+(p M k:ℂ)*E ((k:ℝ)^2*θ)
lemma F_real_pos (M: ℝ) (K: ℕ): 0<∏ k∈Icc 1 K,(1+r M^(k^2)):= by
  apply prod_pos; intro k hk; unfold r; positivity
lemma raw_eq (M θ: ℝ) (K: ℕ): F (Icc 1 K) (r M) θ=
    ((∏ k∈Icc 1 K,(1+r M^(k^2)):ℝ):ℂ)*∏ k∈Icc 1 K,raw M θ k:= by
  unfold F raw
  simp_rw [raw_ratio M θ]
  rw [Finset.prod_mul_distrib]
  push_cast
  rfl
lemma center_prod (M θ: ℝ) (K: ℕ): (∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ))=
    E (-(mean M K)*θ)*∏ k∈Icc 1 K,raw M θ k:= by
  simp_rw [centered_raw]
  rw [Finset.prod_mul_distrib]
  congr 1
  unfold E mean
  rw [←Complex.exp_sum]
  congr 1
  push_cast
  rw [←Finset.sum_neg_distrib,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl; intro k hk; ring
def G (M: ℝ) (K: ℕ) (θ: ℝ): ℂ:= (1-(r M:ℂ)*E θ)*∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)
lemma normalize_eq (M θ: ℝ) (K n: ℕ) (h:mean M K=n):
    differ (Icc 1 K) (r M) n θ=((∏ k∈Icc 1 K,(1+r M^(k^2)):ℝ):ℂ)*G M K θ:= by
  unfold differ coeffTerm G
  rw [raw_eq,center_prod,h]
  ring
lemma G_cont (M: ℝ) (K: ℕ): Continuous (G M K):= by unfold G centered E; fun_prop
lemma G_re_cont (M: ℝ) (K: ℕ): Continuous (fun θ=>(G M K θ).re):= Complex.continuous_re.comp (G_cont M K)
lemma G_norm_cont (M: ℝ) (K: ℕ): Continuous (fun θ=>‖G M K θ‖):= (G_cont M K).norm
lemma conj_E (θ: ℝ): conj (E θ)=E (-θ):= by
  unfold E
  rw [←Complex.exp_conj]
  simp
lemma G_re_even (M: ℝ) (K: ℕ) (θ: ℝ): (G M K (-θ)).re=(G M K θ).re:= by
  have h: conj (G M K θ)=G M K (-θ):= by
    unfold G centered
    simp only [map_sub,map_mul,map_one,map_prod,Complex.conj_ofReal,conj_E,map_add]
    congr 1
    apply prod_congr rfl
    intro k hk
    congr 1 <;> congr 1 <;> ring
  rw [←h,Complex.conj_re]
end
end Z2a
namespace Z15
open Real Set MeasureTheory
noncomputable section
def gauss (b: ℝ) (j: ℕ) (x: ℝ): ℝ:= x^(2*j)*Real.exp (-b*x^2)
lemma gauss_cont (b:ℝ) (j:ℕ): Continuous (gauss b j):= by unfold gauss; fun_prop
lemma gauss_nonneg (b:ℝ) (j:ℕ) (x:ℝ) (hx:0≤ x): 0≤ gauss b j x:= by unfold gauss; positivity
lemma gauss_deriv (b: ℝ) (j: ℕ) (hj:0<j) (x: ℝ):
    HasDerivAt (gauss b j) (2*x^(2*j-1)*Real.exp (-b*x^2)*((j:ℝ)-b*x^2)) x:= by
  have h1:= (hasDerivAt_id x).pow (2*j)
  have h2:= (((hasDerivAt_id x).pow 2).const_mul (-b)).exp
  have h3:= h1.mul h2
  have hfun: ((id: ℝ→ℝ)^(2*j) * fun x: ℝ=>Real.exp (-b*((id: ℝ→ℝ)^2) x))=
      (fun y:ℝ=>y^(2*j)*Real.exp (-b*y^2)):= by funext y; simp
  rw [hfun] at h3
  have h3': HasDerivAt (fun y:ℝ=>y^(2*j)*Real.exp (-b*y^2))
      ((2*(j:ℝ))*x^(2*j-1)*Real.exp (-b*x^2)+x^(2*j)*(Real.exp (-b*x^2)*(-b*(2*x)))) x:= by
    simpa only [Pi.mul_apply,Pi.pow_apply,id_eq,Nat.cast_mul,Nat.cast_ofNat,mul_one,pow_one,show (2:ℕ)-1=1 by decide] using h3
  have he: x^(2*j)=x^(2*j-1)*x:= by rw [←pow_succ,show 2*j-1+1=2*j by omega]
  have hh: (2*(j:ℝ))*x^(2*j-1)*Real.exp (-b*x^2)+x^(2*j)*(Real.exp (-b*x^2)*(-b*(2*x)))=
      2*x^(2*j-1)*Real.exp (-b*x^2)*((j:ℝ)-b*x^2):= by rw [he]; ring
  rw [hh] at h3'
  exact h3'
lemma gauss_increasing (b: ℝ) (j:ℕ) (hb:0<b) (hj:0<j):
    MonotoneOn (gauss b j) (Icc 0 (Real.sqrt (j/b))):= by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (gauss_cont b j).continuousOn
  · intro x hx; exact (gauss_deriv b j hj x).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx': x∈Icc 0 (Real.sqrt (j/b)):= interior_subset hx
    have hx0: 0≤ x:= hx'.1
    have hh: x^2≤(j:ℝ)/b:= (pow_le_pow_left₀ hx'.1 hx'.2 2).trans_eq (Real.sq_sqrt (by positivity))
    rw [(gauss_deriv b j hj x).deriv]
    have h:= (le_div_iff₀ hb).mp hh
    exact mul_nonneg (by positivity) (by linarith)
lemma gauss_decreasing (b: ℝ) (j:ℕ) (hb:0<b) (hj:0<j):
    AntitoneOn (gauss b j) (Ici (Real.sqrt (j/b))):= by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (gauss_cont b j).continuousOn
  · intro x hx; exact (gauss_deriv b j hj x).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx': x∈Ici (Real.sqrt (j/b)):= interior_subset hx
    have hx0: 0≤ x:= (Real.sqrt_nonneg _).trans hx'
    have hh: (j:ℝ)/b≤ x^2:= by rw [←Real.sq_sqrt (show 0≤(j:ℝ)/b by positivity)]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx' 2
    rw [(gauss_deriv b j hj x).deriv]
    have h:= (div_le_iff₀ hb).mp hh
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
lemma gauss_peak (b: ℝ) (j:ℕ) (hb:0<b):
    gauss b j (Real.sqrt (j/b))=((j:ℝ)/b)^j*Real.exp (-(j:ℝ)):= by
  unfold gauss
  rw [pow_mul,Real.sq_sqrt (show 0≤(j:ℝ)/b by positivity)]
  congr 1; congr 1; field_simp <;> ring
end
end Z15
namespace Z28
open Real Set MeasureTheory
noncomputable section
lemma integral_moment (j: ℕ) (b: ℝ) (hb:0<b):
    (∫ x in Ioi (0:ℝ),x^j*Real.exp (-b*x^2))=
    b^(-((j:ℝ)+1)/2)*(1/2)*Real.Gamma (((j:ℝ)+1)/2):= by
  have h:= integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(j:ℝ)) (b:=b) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) j]) hb
  simpa only [Real.rpow_natCast,Real.rpow_two] using h
lemma integral2: (∫ x in Ioi (0:ℝ),x^2*Real.exp (-x^2))=Real.sqrt Real.pi/4:= by
  have h:=integral_moment 2 1 (by norm_num)
  norm_num [Real.one_rpow] at h
  have hG: Real.Gamma (3/2)=Real.sqrt Real.pi/2:= by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]; ring
  rw [hG] at h
  convert h using 1 <;> ring
lemma integral4: (∫ x in Ioi (0:ℝ),x^4*Real.exp (-x^2))=3*Real.sqrt Real.pi/8:= by
  have h:=integral_moment 4 1 (by norm_num)
  norm_num [Real.one_rpow] at h
  have hG: Real.Gamma (5/2)=3*Real.sqrt Real.pi/4:= by
    rw [show (5/2:ℝ)=3/2+1 by norm_num,Real.Gamma_add_one (by norm_num),show (3/2:ℝ)=1/2+1 by norm_num,
      Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]; ring
  rw [hG] at h
  convert h using 1 <;> ring
lemma integral6: (∫ x in Ioi (0:ℝ),x^6*Real.exp (-x^2))=15*Real.sqrt Real.pi/16:= by
  have h:=integral_moment 6 1 (by norm_num)
  norm_num [Real.one_rpow] at h
  have hG: Real.Gamma (7/2)=15*Real.sqrt Real.pi/8:= by
    rw [show (7/2:ℝ)=5/2+1 by norm_num,Real.Gamma_add_one (by norm_num),show (5/2:ℝ)=3/2+1 by norm_num,
      Real.Gamma_add_one (by norm_num),show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]; ring
  rw [hG] at h
  convert h using 1 <;> ring
end
end Z28
namespace Z2c
open Finset Real Set MeasureTheory
open scoped Interval
noncomputable section
set_option maxHeartbeats 500000 in
lemma partition_lower (f: ℝ→ℝ) (pts rate: ℕ→ℝ) (N: ℕ) (hf:Continuous f)
    (hm: ∀ i<N,pts i≤ pts (i+1))
    (h: ∀ i<N,∀ x∈Icc (pts i) (pts (i+1)),rate i≤ f x):
    ∑ i∈range N,rate i*(pts (i+1)-pts i)≤∫ x in pts 0..pts N,f x:= by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsmall:= ih (fun i hi=>hm i (by omega)) (fun i hi=>h i (by omega))
    have hc: IntervalIntegrable (fun _: ℝ=>rate N) volume (pts N) (pts (N+1)):= continuous_const.intervalIntegrable _ _
    have hf': IntervalIntegrable f volume (pts N) (pts (N+1)):= hf.intervalIntegrable _ _
    have hmono:= intervalIntegral.integral_mono_on (hm N (by omega)) hc hf' (h N (by omega))
    have hmono': rate N*(pts (N+1)-pts N)≤∫ x in pts N..pts (N+1),f x:= by
      simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hmono
    rw [Finset.sum_range_succ,←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (pts 0) (pts N)) (hf.intervalIntegrable (pts N) (pts (N+1)))]
    linarith
lemma partition_upper (f: ℝ→ℝ) (pts rate: ℕ→ℝ) (N: ℕ) (hf:Continuous f)
    (hm: ∀ i<N,pts i≤ pts (i+1))
    (h: ∀ i<N,∀ x∈Icc (pts i) (pts (i+1)),f x≤ rate i):
    (∫ x in pts 0..pts N,f x)≤∑ i∈range N,rate i*(pts (i+1)-pts i):= by
  have hh:= partition_lower (fun x=>-f x) pts (fun i=>-rate i) N hf.neg hm (fun i hi x hx=>by linarith [h i hi x hx])
  simp only [neg_mul,sum_neg_distrib,intervalIntegral.integral_neg] at hh
  linarith
end
end Z2c
namespace Z2h
open Finset Real Set MeasureTheory Z2c
open scoped Interval
noncomputable section
lemma peak_cell (f: ℝ→ℝ) (a l u: ℝ) (ha:0≤ a) (hl:0≤ l)
    (hm:MonotoneOn f (Icc 0 a)) (hn:AntitoneOn f (Ici a))
    {x: ℝ} (hx:x∈Icc l u): min (f l) (f u)≤ f x:= by
  by_cases h:x≤ a
  · exact (min_le_left _ _).trans (hm ⟨hl,hx.1.trans h⟩ ⟨hl.trans hx.1,h⟩ hx.1)
  · have ha': a≤ x:= le_of_lt (lt_of_not_ge h)
    exact (min_le_right _ _).trans (hn ha' (ha'.trans hx.2) hx.2)
set_option maxHeartbeats 500000 in
lemma peak_rises (f: ℝ→ℝ) (M a: ℝ) (hM:0<M) (ha:0≤ a)
    (hm:MonotoneOn f (Icc 0 a)) (hn:AntitoneOn f (Ici a)) (N: ℕ):
    let x:= fun i:ℕ=>(i:ℝ)/M
    let v:= ∑ i∈range N,(f (x (i+1))-min (f (x i)) (f (x (i+1))))
    v≤ f a-f 0 ∧ (x N≤ a → v=f (x N)-f 0):= by
  dsimp only
  let x:= fun i:ℕ=>(i:ℝ)/M
  have hx0 (i:ℕ):0≤ x i:= by dsimp[x]; positivity
  have hxmono (i:ℕ):x i≤ x (i+1):= by dsimp[x]; gcongr; omega
  have hpeak (i:ℕ): f (x i)≤ f a:= by
    by_cases hi:x i≤ a
    · exact hm ⟨hx0 i,hi⟩ ⟨ha,le_rfl⟩ hi
    · exact hn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_of_lt (lt_of_not_ge hi))) (le_of_lt (lt_of_not_ge hi))
  change (∑ i∈range N,(f (x (i+1))-min (f (x i)) (f (x (i+1)))))≤ f a-f 0 ∧
    (x N≤ a → (∑ i∈range N,(f (x (i+1))-min (f (x i)) (f (x (i+1)))))=f (x N)-f 0)
  induction N with
  | zero =>
    have h0:= hpeak 0
    simp [x] at h0 ⊢
    linarith
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hle:x (N+1)≤ a
    · have hN:= (hxmono N).trans hle
      have he:= ih.2 hN
      have hr:= hm ⟨hx0 N,hN⟩ ⟨hx0 (N+1),hle⟩ (hxmono N)
      rw [he,min_eq_left hr]
      have hpk:=hpeak (N+1)
      constructor
      · linarith
      · intro _; ring
    · by_cases hN:x N≤ a
      · have he:=ih.2 hN
        rw [he]
        have hp:=hpeak (N+1)
        have hp0:=hpeak N
        constructor
        · by_cases hh:f (x N)≤ f (x (N+1))
          · rw [min_eq_left hh]; linarith
          · rw [min_eq_right (le_of_lt (lt_of_not_ge hh))]; linarith
        · intro hh; exact False.elim (hle hh)
      · have haN:= le_of_lt (lt_of_not_ge hN)
        have hdec:=hn haN (haN.trans (hxmono N)) (hxmono N)
        rw [min_eq_right hdec]
        constructor
        · linarith [ih.1]
        · intro hh; exact False.elim (hle hh)
set_option maxHeartbeats 500000 in
lemma unimodal_upper_finite (f: ℝ→ℝ) (M a: ℝ) (N: ℕ) (hM:0<M) (ha:0≤ a)
    (hf:Continuous f) (hm:MonotoneOn f (Icc 0 a)) (hn:AntitoneOn f (Ici a)):
    (∑ i∈range N,f (((i+1:ℕ):ℝ)/M))≤ M*(∫ x in 0..(N:ℝ)/M,f x)+f a-f 0:= by
  let x:= fun i:ℕ=>(i:ℝ)/M
  let rate:= fun i:ℕ=>min (f (x i)) (f (x (i+1)))
  have hx0 (i:ℕ):0≤ x i:= by dsimp[x]; positivity
  have hxmono (i:ℕ):x i≤ x (i+1):= by dsimp[x]; gcongr; omega
  have hr:= partition_lower f x rate N hf (fun i _=>hxmono i) (fun i _ y hy=>peak_cell f a _ _ ha (hx0 i) hm hn hy)
  have hwidth (i:ℕ):x (i+1)-x i=1/M:= by dsimp[x]; push_cast; ring
  simp_rw [hwidth,←Finset.sum_mul] at hr
  have hp: x 0=0:= by simp[x]
  rw [hp] at hr
  have hr': ∑ i∈range N,rate i≤ M*(∫ y in 0..x N,f y):= by
    rw [mul_comm M]
    apply (div_le_iff₀ hM).mp
    simpa [div_eq_mul_inv] using hr
  have hv:= (peak_rises f M a hM ha hm hn N).1
  change ∑ i∈range N,(f (x (i+1))-rate i)≤ f a-f 0 at hv
  rw [Finset.sum_sub_distrib] at hv
  change ∑ i∈range N,f (x (i+1))≤ M*(∫ y in 0..x N,f y)+f a-f 0
  linarith
end
end Z2h
namespace Z27
open Finset Real Set MeasureTheory Z15 Z2h Z28
open scoped Interval
noncomputable section
set_option maxHeartbeats 500000 in
lemma gauss_upper (M b: ℝ) (j N: ℕ) (hM:0<M) (hb:0<b) (hj:0<j):
    (∑ i∈range N,gauss b j (((i+1:ℕ):ℝ)/M)) ≤
      M*(∫ x in Ioi (0:ℝ),gauss b j x)+((j:ℝ)/b)^j*Real.exp (-(j:ℝ)):= by
  have h:= unimodal_upper_finite (gauss b j) M (Real.sqrt (j/b)) N hM (Real.sqrt_nonneg _)
    (gauss_cont _ _) (gauss_increasing b j hb hj) (gauss_decreasing b j hb hj)
  rw [gauss_peak b j hb] at h
  have hzero: gauss b j 0=0:= by unfold gauss; simp [show 2*j≠0 by omega]
  rw [hzero,sub_zero] at h
  have hi: IntegrableOn (gauss b j) (Ioi (0:ℝ)):= by
    have hh:= integrableOn_rpow_mul_exp_neg_mul_sq (b:=b) hb (s:=((2*j:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) (2*j)])
    change IntegrableOn (fun x: ℝ=>x^(2*j)*Real.exp (-b*x^2)) (Ioi (0:ℝ))
    simpa only [Real.rpow_natCast] using hh
  have hnon: 0≤ᵐ[volume.restrict (Ioi (0:ℝ))] gauss b j:= by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact gauss_nonneg b j x hx.le
  have hs: Ioc (0:ℝ) ((N:ℝ)/M) ≤ᵐ[volume] Ioi 0:= Filter.Eventually.of_forall (fun x hx=>hx.1)
  have hv:= setIntegral_mono_set hi hnon hs
  rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(N:ℝ)/M by positivity)] at h
  have hmul:=mul_le_mul_of_nonneg_left hv hM.le
  linarith
end
end Z27
namespace Z26
open Finset Real Set MeasureTheory Z15 Z27 Z28 Z2j
noncomputable section
lemma sum_shift {α: Type*} [AddCommMonoid α] (f:ℕ→α) (K:ℕ):
    ∑ k∈Icc 1 K,f k = ∑ i∈range K,f (i+1):= by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (by omega: 1≤ K+1),sum_range_succ,ih]
lemma moment_scale (M: ℝ) (hM:0<M) (j K: ℕ) (hj:0<j):
    (∑ k∈Icc 1 K,p M k*(k:ℝ)^(2*j)) ≤
      M^(2*j)*(M*(∫ x in Ioi (0:ℝ),gauss 1 j x)+(j:ℝ)^j*Real.exp (-(j:ℝ))):= by
  rw [sum_shift]
  have h0: (∑ i∈range K,p M (i+1)*((i+1:ℕ):ℝ)^(2*j)) ≤
      ∑ i∈range K,M^(2*j)*gauss 1 j (((i+1:ℕ):ℝ)/M):= by
    apply sum_le_sum
    intro i hi
    have hp:=mul_le_mul_of_nonneg_right (p_exp_upper M (i+1)) (by positivity: 0≤((i+1:ℕ):ℝ)^(2*j))
    apply hp.trans
    unfold gauss
    rw [neg_mul,one_mul,show -(((i+1:ℕ):ℝ)/M)^2=-((i+1:ℕ):ℝ)^2/M^2 by rw [div_pow]; ring,div_pow]
    apply le_of_eq
    field_simp
  rw [←Finset.mul_sum] at h0
  have hh:= gauss_upper M 1 j K hM (by norm_num) hj
  rw [div_one] at hh
  exact h0.trans (mul_le_mul_of_nonneg_left hh (by positivity))
lemma sqrtpi_upper: Real.sqrt Real.pi<1.773:= by
  have h:=Real.sq_sqrt Real.pi_pos.le
  have hs:=Real.sqrt_nonneg Real.pi
  nlinarith [Real.pi_lt_d4]
lemma exp_neg_one_upper: Real.exp (-1)≤0.368:= by
  rw [Real.exp_neg,←one_div]
  apply (div_le_iff₀ (Real.exp_pos 1)).mpr
  linarith [Real.exp_one_gt_d9]
lemma exp_neg_two_upper: Real.exp (-2)≤(0.368:ℝ)^2:= by
  rw [show (-2:ℝ)=(-1)+(-1) by norm_num,Real.exp_add,←pow_two]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_one_upper 2
lemma exp_neg_three_upper: Real.exp (-3)≤(0.368:ℝ)^3:= by
  rw [show (-3:ℝ)=(-1)+(-1)+(-1) by norm_num,Real.exp_add,Real.exp_add]
  simpa [pow_succ,pow_two] using pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_one_upper 3
lemma moment4 (M:ℝ) (K:ℕ) (hM:0<M):
    (∑ k∈Icc 1 K,p M k*(k:ℝ)^4) ≤ M^4*(0.665*M+0.542):= by
  have h:=moment_scale M hM 2 K (by decide)
  norm_num [gauss] at h
  rw [integral4] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi: 3*Real.sqrt Real.pi/8≤0.665:= by linarith [sqrtpi_upper]
  have hp: 4*Real.exp (-2)≤0.542:= by linarith [exp_neg_two_upper]
  linarith [mul_le_mul_of_nonneg_left hi hM.le]
lemma moment6 (M:ℝ) (K:ℕ) (hM:0<M):
    (∑ k∈Icc 1 K,p M k*(k:ℝ)^6) ≤ M^6*(1.663*M+1.35):= by
  have h:=moment_scale M hM 3 K (by decide)
  norm_num [gauss] at h
  rw [integral6] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi: 15*Real.sqrt Real.pi/16≤1.663:= by linarith [sqrtpi_upper]
  have hp: 27*Real.exp (-3)≤1.35:= by linarith [exp_neg_three_upper]
  linarith [mul_le_mul_of_nonneg_left hi hM.le]
lemma moment4_small (M:ℝ) (K:ℕ) (hM:64≤ M):
    (∑ k∈Icc 1 K,p M k*(k:ℝ)^4) ≤ 0.674*M^5:= by
  apply (moment4 M K (by linarith)).trans
  calc
    _ ≤ M^4*(0.674*M):= mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _:= by ring
lemma moment6_small (M:ℝ) (K:ℕ) (hM:64≤ M):
    (∑ k∈Icc 1 K,p M k*(k:ℝ)^6) ≤ 1.686*M^7:= by
  apply (moment6 M K (by linarith)).trans
  calc
    _ ≤ M^6*(1.686*M):= mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _:= by ring
lemma moment4_large (M:ℝ) (K:ℕ) (hM:225≤ M):
    (∑ k∈Icc 1 K,p M k*(k:ℝ)^4) ≤ 0.67*M^5:= by
  apply (moment4 M K (by linarith)).trans
  calc
    _ ≤ M^4*(0.67*M):= mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _:= by ring
lemma moment6_large (M:ℝ) (K:ℕ) (hM:225≤ M):
    (∑ k∈Icc 1 K,p M k*(k:ℝ)^6) ≤ 1.67*M^7:= by
  apply (moment6 M K (by linarith)).trans
  calc
    _ ≤ M^6*(1.67*M):= mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _:= by ring
end
end Z26
namespace Z2i
open Finset Real Complex MeasureTheory Z1 Z2j Z2a Zn
open scoped Interval
noncomputable section
lemma even_int (f: ℝ→ℝ) (hf:Continuous f) (he: ∀ θ,f (-θ)=f θ) (t: ℝ):
    (∫ θ in -t..t,f θ)=2*(∫ θ in 0..t,f θ):= by
  have hi: (∫ θ in 0..t,f (-θ))=(∫ θ in -t..0,f θ):= by
    rw [intervalIntegral.integral_comp_neg,neg_zero]
  simp_rw [he] at hi
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-t) 0) (hf.intervalIntegrable 0 t),←hi]
  ring
set_option maxHeartbeats 500000 in
lemma strict_large (n: ℕ) (hn:100000≤ n)
    (saddle: ∃ M: ℝ,64≤ M ∧ 4*M≤(n.sqrt:ℝ) ∧ mean M n.sqrt=n)
    (pos: ∀ M: ℝ,∀ K:ℕ,64≤ M → 4*M≤ K → 0<∫ θ in 0..Real.pi,(G M K θ).re):
    Z17.r (n-1)<Z17.r n:= by
  let K:=n.sqrt
  obtain ⟨M,hM,hK,hm⟩:=saddle
  have hp:=pos M K hM hK
  have hpos: 0<∫ θ in -Real.pi..Real.pi,(G M K θ).re:= by
    rw [even_int _ (G_re_cont M K) (G_re_even M K)]
    linarith
  have hd: 0<∫ θ in -Real.pi..Real.pi,(differ (Icc 1 K) (r M) n θ).re:= by
    have he (θ:ℝ): (differ (Icc 1 K) (r M) n θ).re =
        (∏ k∈Icc 1 K,(1+r M^(k^2)))*(G M K θ).re:= by
      rw [normalize_eq M θ K n hm]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul]
    exact mul_pos (F_real_pos M K) hpos
  have hs:=strict_from_integral (Icc 1 K) (r M) n (by omega) (by unfold r; positivity) hd
  have hK1:n<(K+1)^2:=Nat.lt_succ_sqrt' n
  rw [Z17.eq_count K (n-1) (by omega),Z17.eq_count K n hK1]
  exact hs
theorem root_from_positive
    (saddle: ∀ n:ℕ,100000≤ n → ∃ M:ℝ,64≤ M ∧ 4*M≤(n.sqrt:ℝ) ∧ mean M n.sqrt=n)
    (pos: ∀ M: ℝ,∀ K:ℕ,64≤ M → 4*M≤ K → 0<∫ θ in 0..Real.pi,(G M K θ).re):
    (∀ n:ℕ,N₀ < n → a Z17.r n = -1 ∨ 37163 ≤ a Z17.r n) ∧
    (∀ m:ℕ,37163 ≤ m → ∃ n:ℕ,N₀ < n ∧ a Z17.r n=m) ∧
    (∀ n n':ℕ,N₀ < n → n < n' → a Z17.r n≠-1 →
      a Z17.r n'≠-1 → a Z17.r n<a Z17.r n'):= by
  apply inverse_of_growth
  · exact Z10.finite_early
  · rw [Z10.finite_first]; decide
  · intro m hm
    change 37163 ≤ m at hm
    by_cases h:m+1≤ 100000
    · simpa using Z10.finite_strict (m+1) (by omega) h
    · simpa using strict_large (m+1) (by omega) (saddle (m+1) (by omega)) pos
end
end Z2i
namespace Z1z
abbrev D: Nat:= 1024
abbrev E: Nat:= 131072^32
def upper (k:Nat): Nat:=
  let d:=E+(131072+k^2)^32
  (D*k^2*E+d-1)/d
def bound: Nat:= ((List.range 256).map (fun i=>upper (i+1))).foldl (·+·) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mean_num: bound ≤ 96000*D:= by decide +kernel
end Z1z
namespace Z22
open Real Finset Set MeasureTheory Z2j
noncomputable section
lemma binomial32_lower (x: ℝ) (hx:0≤ x): (1+x/32)^32≤ Real.exp x:= by
  have h:= Real.add_one_le_exp (x/32)
  have h': 1+x/32≤ Real.exp (x/32):= by linarith
  have hp:= pow_le_pow_left₀ (by linarith: 0≤ 1+x/32) h' 32
  rw [←Real.exp_nat_mul] at hp
  simpa only [Nat.cast_ofNat,show (32:ℝ)*(x/32)=x by ring] using hp
lemma ceil_mul (n d: ℕ) (hd:0<d): n≤((n+d-1)/d)*d:= by
  have h:= Nat.mod_add_div (n+d-1) d
  have hh:= Nat.mod_lt (n+d-1) hd
  rw [Nat.mul_comm d] at h
  omega
set_option maxHeartbeats 500000 in
lemma upper_point (k: ℕ): p 64 k*(k:ℝ)^2≤(Z1z.upper k:ℝ)/1024:= by
  let E: ℕ:= Z1z.E
  let d:= E+(131072+k^2)^32
  have hd: 0<d:= by dsimp[d,E,Z1z.E]; positivity
  have he: (0:ℝ)<E:= by dsimp[E,Z1z.E]; positivity
  have hD: (0:ℝ)<d:= by exact_mod_cast hd
  have hceil:= ceil_mul (1024*k^2*E) d hd
  have hceil': (1024:ℝ)*(k:ℝ)^2*E≤(Z1z.upper k:ℝ)*d:= by
    exact_mod_cast hceil
  have hb: (1+(k:ℝ)^2/131072)^32≤ Real.exp ((k:ℝ)^2/4096):= by
    have h:= binomial32_lower ((k:ℝ)^2/4096) (by positivity)
    convert h using 1 <;> ring
  have hr: 1+(1+(k:ℝ)^2/131072)^32=(d:ℝ)/E:= by
    dsimp[d,E,Z1z.E]
    push_cast
    rw [show 1+(k:ℝ)^2/131072=(131072+(k:ℝ)^2)/131072 by ring,div_pow]
    field_simp
    ring
  have h1: p 64 k*(k:ℝ)^2≤(k:ℝ)^2/(1+(1+(k:ℝ)^2/131072)^32):= by
    unfold p
    rw [show (64:ℝ)^2=4096 by norm_num]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hb])
  apply h1.trans
  rw [hr,div_div_eq_mul_div]
  apply (div_le_div_iff₀ hD (by norm_num: (0:ℝ)<1024)).mpr
  nlinarith only [hceil']
end
end Z22
namespace Z22
open Real Finset Set MeasureTheory Z2j Z26
noncomputable section
lemma fold_sum (f: ℕ→ℕ) (N: ℕ): ((List.range N).map f).foldl (·+·) 0=∑ i∈range N,f i:= by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ,List.map_append,List.foldl_append,Finset.sum_range_succ]; simp [ih]
lemma first256: (∑ k∈Icc 1 256,p 64 k*(k:ℝ)^2)≤ 96000:= by
  have hh: (∑ k∈Icc 1 256,p 64 k*(k:ℝ)^2)≤∑ k∈Icc 1 256,(Z1z.upper k:ℝ)/1024:= by
    exact sum_le_sum (fun k _=>upper_point k)
  apply hh.trans
  rw [sum_shift,←Finset.sum_div]
  have hn:=Z1z.mean_num
  unfold Z1z.bound at hn
  rw [fold_sum] at hn
  have hn': (∑ i∈range 256,(Z1z.upper (i+1):ℝ))≤ 96000*1024:= by exact_mod_cast hn
  exact (div_le_iff₀ (by norm_num)).mpr hn'
end
end Z22
namespace Z21
open Real Finset Z2j Z26 Z22
noncomputable section
lemma tail_point (k: ℕ) (hk:256≤ k): p 64 k*(k:ℝ)^2≤ 8192*Real.exp (-(k:ℝ)/32):= by
  let t:ℝ:= (k:ℝ)^2/4096
  have ht: 0≤ t:= by dsimp[t]; positivity
  calc
    _ ≤ Real.exp (-t)*(k:ℝ)^2:= by
      have h:=mul_le_mul_of_nonneg_right (p_exp_upper 64 k) (by positivity: 0≤(k:ℝ)^2)
      simpa [t,show (64:ℝ)^2=4096 by norm_num,neg_div] using h
    _ = 4096*(t*Real.exp (-t)):= by dsimp[t]; ring
    _ ≤ 4096*(2*Real.exp (t/2)*Real.exp (-t)):= by
      have h:=Real.add_one_le_exp (t/2)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)) (by norm_num)
    _ = 8192*Real.exp (-t/2):= by
      rw [mul_assoc,←Real.exp_add,show t/2 + -t=-t/2 by ring]
      ring
    _ ≤ _:= by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hkR: (256:ℝ)≤ k:= by exact_mod_cast hk
      have hp:=mul_nonneg (sub_nonneg.mpr hkR) (show 0≤(k:ℝ) by positivity)
      dsimp[t]; nlinarith only [hp]
lemma sum_Icc_offset {α: Type*} [AddCommMonoid α] (f: ℕ→α) (a N:ℕ):
    ∑ k∈Icc (a+1) (a+N),f k = ∑ i∈range N,f (a+i+1):= by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show a+(N+1)=(a+N)+1 by omega,Finset.sum_Icc_succ_top (by omega: a+1≤ a+N+1),Finset.sum_range_succ,ih]
set_option maxHeartbeats 500000 in
lemma tail_geom (K: ℕ): (∑ k∈Icc 257 K,Real.exp (-(k:ℝ)/32))≤ 33*Real.exp (-8):= by
  by_cases hK:256≤ K
  · let N:=K-256
    have he: K=256+N:= by dsimp[N]; omega
    rw [he,sum_Icc_offset]
    let q:=Real.exp (-(1:ℝ)/32)
    have hq0: 0≤ q:= Real.exp_nonneg _
    have hq1: q≤ 32/33:= by
      dsimp[q]
      rw [show -(1:ℝ)/32=-(1/32) by ring,Real.exp_neg,←one_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith [Real.add_one_le_exp (1/32:ℝ)]
    have hq: q<1:= by linarith
    have heg (i:ℕ): Real.exp (-((256+i+1:ℕ):ℝ)/32)=Real.exp (-8)*q^(i+1):= by
      dsimp[q]
      rw [←Real.exp_nat_mul,←Real.exp_add]
      push_cast; congr 1; ring
    simp_rw [heg]
    rw [←Finset.mul_sum]
    have hsum: (∑ i∈range N,q^(i+1))≤ 33:= by
      calc
        _ ≤ ∑ i∈range N,q^i:= by
          apply sum_le_sum; intro i hi
          rw [pow_succ]
          simpa using mul_le_mul_of_nonneg_left hq.le (show 0≤ q^i by positivity)
        _ ≤ ∑' i:ℕ,q^i:= Summable.sum_le_tsum _ (fun _ _=>by positivity) (summable_geometric_of_lt_one hq0 hq)
        _ = (1-q)⁻¹:= tsum_geometric_of_lt_one hq0 hq
        _ ≤ 33:= by rw [←one_div]; apply (div_le_iff₀ (by linarith)).mpr; linarith
    linarith only [mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg (-8))]
  · have he: Icc 257 K=∅:= by apply Icc_eq_empty_of_lt; omega
    rw [he]; simp; positivity
lemma tail_sum (K:ℕ): (∑ k∈Icc 257 K,p 64 k*(k:ℝ)^2)≤ 100:= by
  calc
    _ ≤ ∑ k∈Icc 257 K,8192*Real.exp (-(k:ℝ)/32):= by
      exact sum_le_sum (fun k hk=>tail_point k (by have h:=(mem_Icc.mp hk).1; omega))
    _ = 8192*(∑ k∈Icc 257 K,Real.exp (-(k:ℝ)/32)):= by rw [Finset.mul_sum]
    _ ≤ 8192*(33*Real.exp (-8)):= mul_le_mul_of_nonneg_left (tail_geom K) (by norm_num)
    _ ≤ 100:= by
      have h: Real.exp (-8)≤(0.368:ℝ)^8:= by
        rw [show (-8:ℝ)=((8:ℕ):ℝ)*(-1) by norm_num,Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_one_upper 8
      norm_num at h
      linarith
lemma mean64 (K: ℕ): mean 64 K≤ 96100:= by
  unfold mean
  let f:=fun k:ℕ=>p 64 k*(k:ℝ)^2
  let s:=Icc 1 K
  have hsplit:= sum_filter_add_sum_filter_not s (fun k=>k≤ 256) f
  change ∑ k∈s,f k≤ 96100
  rw [←hsplit]
  have h1: (∑ k∈s.filter (fun k=>k≤ 256),f k)≤∑ k∈Icc 1 256,f k:= by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk; exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1,(mem_filter.mp hk).2⟩
    · intro k hk hnot; dsimp[f]; exact mul_nonneg (p_pos _ _).le (sq_nonneg _)
  have h2: (∑ k∈s.filter (fun k=>¬k≤ 256),f k)≤∑ k∈Icc 257 K,f k:= by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk; exact mem_Icc.mpr ⟨by have hh:=(mem_filter.mp hk).2; omega,(mem_Icc.mp (mem_filter.mp hk).1).2⟩
    · intro k hk hnot; dsimp[f]; exact mul_nonneg (p_pos _ _).le (sq_nonneg _)
  linarith only [h1,h2,first256,tail_sum K]
end
end Z21
namespace Z20
open Finset Real Z2j Z26
noncomputable section
def w (j: ℕ): ℕ:= match j with
| 0 => 4800 | 1 => 4300 | 2 => 3500 | 3 => 2600 | 4 => 1650
| 5 => 900 | 6 => 420 | 7 => 160 | 8 => 55 | 9 => 16 | _ => 0
def inc (j: ℕ): ℕ:= w j - w (j+1)
lemma exp_upper128 (x: ℝ) (hx:0≤ x) (hx':x<128):
    Real.exp x≤ 1/(1-x/128)^128:= by
  have h:= Real.add_one_le_exp (-x/128)
  have h': 1-x/128≤ Real.exp (-x/128):= by linarith
  have hh: 0<1-x/128:= by linarith
  have hl:= pow_le_pow_left₀ hh.le h' 128
  rw [←Real.exp_nat_mul,Nat.cast_ofNat,show (128:ℝ)*(-x/128)=-x by ring,Real.exp_neg] at hl
  apply (le_div_iff₀ (pow_pos hh 128)).mpr
  have hmul:=mul_le_mul_of_nonneg_right hl (Real.exp_nonneg x)
  rw [inv_mul_cancel₀ (Real.exp_ne_zero x),mul_comm] at hmul
  exact hmul
lemma table_cert (j:ℕ) (hj:j<10):
    (w j:ℝ)*(1+1/(1-(((j+1:ℕ):ℝ)/4)^2/128)^128)≤ 10000:= by
  interval_cases j <;> norm_num [w]
set_option maxHeartbeats 1000000 in
lemma p_lower_bin (K k j: ℕ) (hK:0<K) (hj:j<10) (hk:k≤(j+1)*K/16):
    (w j:ℝ)/10000≤ p ((K:ℝ)/4) k:= by
  have hK': 0<(K:ℝ):= by exact_mod_cast hK
  have h: 16*k≤(j+1)*K:= by
    have hh:= Nat.div_mul_le_self ((j+1)*K) 16
    have hmul:= Nat.mul_le_mul_right 16 hk
    exact (by simpa [Nat.mul_comm] using hmul.trans hh)
  have hx: (k:ℝ)/((K:ℝ)/4)≤((j+1:ℕ):ℝ)/4:= by
    apply (div_le_iff₀ (by positivity: (0:ℝ)<(K:ℝ)/4)).mpr
    have h': (16:ℝ)*(k:ℝ)≤((j+1:ℕ):ℝ)*K:= by exact_mod_cast h
    nlinarith only [h']
  have ht: (k:ℝ)^2/((K:ℝ)/4)^2≤(((j+1:ℕ):ℝ)/4)^2:= by
    rw [←div_pow]
    exact pow_le_pow_left₀ (by positivity) hx 2
  have hsmall: (((j+1:ℕ):ℝ)/4)^2<128:= by
    have hj': ((j+1:ℕ):ℝ)≤ 10:= by exact_mod_cast (show j+1≤ 10 by omega)
    have hh:=pow_le_pow_left₀ (by positivity: 0≤((j+1:ℕ):ℝ)/4) (by linarith: ((j+1:ℕ):ℝ)/4≤ 2.5) 2
    linarith
  have he:= (Real.exp_le_exp.mpr ht).trans (exp_upper128 _ (by positivity) hsmall)
  unfold p
  apply (le_div_iff₀ (by positivity)).mpr
  have hw:=mul_le_mul_of_nonneg_left (show 1+Real.exp ((k:ℝ)^2/((K:ℝ)/4)^2)≤ 1+1/(1-(((j+1:ℕ):ℝ)/4)^2/128)^128 by linarith only [he]) (show (0:ℝ)≤(w j:ℝ) by positivity)
  have htab:=table_cert j hj
  nlinarith only [hw,htab]
def weight (K k:ℕ): ℕ:= ∑ j∈range 10,if k≤(j+1)*K/16 then inc j else 0
lemma weight_tail_eq (i: ℕ) (hi:i<10): (∑ j∈range 10,if i≤ j then inc j else 0)=w i:= by
  interval_cases i <;> decide
lemma weight_sound (K k: ℕ) (hK:0<K): (weight K k:ℝ)/10000≤ p ((K:ℝ)/4) k:= by
  classical
  by_cases h: ∃ j,j<10 ∧ k≤(j+1)*K/16
  · let i:=Nat.find h
    have hi:= Nat.find_spec h
    have hiff (j:ℕ) (hj:j<10): k≤(j+1)*K/16 ↔ i≤ j:= by
      constructor
      · intro hk; exact Nat.find_min' h ⟨hj,hk⟩
      · intro hij
        exact hi.2.trans (Nat.div_le_div_right (Nat.mul_le_mul_right K (by omega)))
    have he: weight K k=w i:= by
      unfold weight
      rw [←weight_tail_eq i hi.1]
      apply sum_congr rfl; intro j hj; simp only [hiff j (mem_range.mp hj)]
    rw [he]
    exact p_lower_bin K k i hK hi.1 hi.2
  · have he: weight K k=0:= by
      unfold weight; apply sum_eq_zero; intro j hj
      simp [show ¬k≤(j+1)*K/16 from fun hh=>h ⟨j,mem_range.mp hj,hh⟩]
    rw [he]; simp [div_nonneg,(p_pos _ _).le]
lemma prefix_sq (N:ℕ): (∑ k∈Icc 1 N,(k:ℝ)^2)=(N:ℝ)*(N+1)*(2*N+1)/6:= by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega: 1≤ N+1),ih]
    push_cast; ring
def weighted (K:ℕ): ℝ:= ∑ j∈range 10,(inc j:ℝ)*
    (((j+1)*K/16:ℕ):ℝ)*(((((j+1)*K/16:ℕ):ℝ))+1)*(2*((((j+1)*K/16:ℕ):ℝ))+1)/6
lemma weighted_eq (K:ℕ): (∑ k∈Icc 1 K,(weight K k:ℝ)*(k:ℝ)^2)=weighted K:= by
  unfold weight weighted
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  have hJ: j+1≤ 16:= by have h:=mem_range.mp hj; omega
  have hbound: (j+1)*K/16≤ K:= by
    apply Nat.div_le_of_le_mul
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right K hJ
  have he: (Icc 1 K).filter (fun k=>k≤(j+1)*K/16)=Icc 1 ((j+1)*K/16):= by
    ext k; simp; omega
  simp_rw [ite_mul,zero_mul,←Finset.sum_filter]
  rw [he,←Finset.mul_sum,prefix_sq]
  ring
lemma bin_div (j q r:ℕ): j*(16*q+r)/16=j*q+j*r/16:= by
  rw [mul_add,show j*(16*q)=16*(j*q) by ring,add_comm,Nat.add_mul_div_left _ _ (by decide),add_comm]
lemma bin_div_zero (j q:ℕ): j*(16*q)/16=j*q:= by
  simpa using bin_div j q 0
end
end Z20
namespace Z20
open Real Finset Z2j Z26
noncomputable section
lemma weighted_mono (K K': ℕ) (h:K≤ K'): weighted K≤ weighted K':= by
  unfold weighted
  apply sum_le_sum
  intro j hj
  have hh: ((j+1)*K/16:ℕ)≤(j+1)*K'/16:= Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have hhR: ((((j+1)*K/16:ℕ):ℝ))≤(((j+1)*K'/16:ℕ):ℝ):= by exact_mod_cast hh
  gcongr
lemma weighted_gt_base (q:ℕ):
    10000*((((16*(q+19):ℕ):ℝ)+16)^2) < weighted (16*(q+19)):= by
  have hq: (0:ℝ)≤ q:= by positivity
  have hq2: 0≤(q:ℝ)^2:= by positivity
  have hq3: 0≤(q:ℝ)^3:= by positivity
  norm_num [weighted,Finset.sum_range_succ,inc,w,bin_div_zero]
  push_cast
  nlinarith only [hq,hq2,hq3]
lemma weighted_gt_bin (q r:ℕ) (hr:r<16):
    10000*((((16*(q+19)+r:ℕ):ℝ)+1)^2) < weighted (16*(q+19)+r):= by
  have hR: (r:ℝ)<16:= by exact_mod_cast hr
  have hR': (r:ℝ)≤ 15:= by exact_mod_cast (show r≤ 15 by omega)
  have h0: ((((16*(q+19)+r:ℕ):ℝ))+1)≤(((16*(q+19):ℕ):ℝ))+16:= by push_cast; linarith
  have hh:= pow_le_pow_left₀ (by positivity: 0≤(((16*(q+19)+r:ℕ):ℝ))+1) h0 2
  exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_lt ((weighted_gt_base q).trans_le (weighted_mono _ _ (by omega)))
lemma mean_lower (K:ℕ) (hK:316≤ K): ((K:ℝ)+1)^2 < mean ((K:ℝ)/4) K:= by
  have hq: 19≤ K/16:= by omega
  let q:= K/16-19
  let r:= K%16
  have hr: r<16:= Nat.mod_lt _ (by decide)
  have he: K=16*(q+19)+r:= by dsimp[q,r]; omega
  have hgt:= weighted_gt_bin q r hr
  rw [←he] at hgt
  have hW: weighted K≤ 10000*mean ((K:ℝ)/4) K:= by
    rw [←weighted_eq,mean,Finset.mul_sum]
    apply sum_le_sum
    intro k hk
    have h:= weight_sound K k (by omega)
    have h':= (div_le_iff₀ (by norm_num: (0:ℝ)<10000)).mp h
    have hh:= mul_le_mul_of_nonneg_right h' (sq_nonneg (k:ℝ))
    nlinarith only [hh]
  linarith only [hgt,hW]
end
end Z20
namespace Z2k
open Real Set Z2j Z21 Z20
noncomputable section
theorem large_saddle (n:ℕ) (hn:100000≤ n):
    ∃ M:ℝ,64≤ M ∧ 4*M≤(n.sqrt:ℝ) ∧ mean M n.sqrt=n:= by
  let K:=n.sqrt
  have hK: 316≤ K:= by
    exact Nat.le_sqrt.mpr (by omega)
  have hK1: n<(K+1)^2:= Nat.lt_succ_sqrt' n
  have hK': (316:ℝ)≤ K:= by exact_mod_cast hK
  have hLU: (64:ℝ)≤(K:ℝ)/4:= by linarith
  have hnR: (100000:ℝ)≤ n:= by exact_mod_cast hn
  have hl: mean 64 K≤ n:= (mean64 K).trans (by linarith)
  have hu: (n:ℝ) ≤ mean ((K:ℝ)/4) K:= by
    have h:= mean_lower K hK
    have h': (n:ℝ)<((K:ℝ)+1)^2:= by exact_mod_cast hK1
    exact (h'.trans h).le
  obtain ⟨M,hM,hm⟩:= saddle_exists K n 64 ((K:ℝ)/4) (by norm_num) hLU hl hu
  exact ⟨M,hM.1,by linarith [hM.2],hm⟩
end
end Z2k
namespace Z2x
open Real Complex Finset Z1s
noncomputable section
def y (p x: ℝ): ℝ:= 4*p*(1-p)*Real.sin (x/2)^2
lemma y_nonneg (p x: ℝ) (hp:0≤ p) (hp':p≤1): 0≤ y p x:= by unfold y; positivity
lemma y_le (p x: ℝ) (hp:0≤ p) (hp':p≤1): y p x≤ p*x^2:= by
  have hs: |Real.sin (x/2)|≤|x/2|:= Real.abs_sin_le_abs (x:=x/2)
  have hsq:= pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,sq_abs,div_pow] at hsq
  unfold y
  have hmul:=mul_le_mul_of_nonneg_left hsq (show 0≤4*p*(1-p) by positivity)
  have h:= mul_nonneg (sq_nonneg p) (sq_nonneg x)
  nlinarith only [hmul,h]
lemma norm_upper (p x: ℝ): ‖centered p x‖≤ Real.exp (-y p x/2):= by
  have h:=Real.add_one_le_exp (-y p x)
  have hsq: ‖centered p x‖^2≤(Real.exp (-y p x/2))^2:= by
    rw [centered_sq,←show y p x=4*p*(1-p)*Real.sin (x/2)^2 by rfl,←Real.exp_nat_mul]
    norm_num
    have he: (2:ℝ)*(-y p x/2)=-y p x:= by ring
    rw [he]
    linarith only [h]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp hsq
lemma log_lower (z Y: ℝ) (hz:0≤ z) (hzy:z≤ Y) (hY:Y<1):
    -z/(1-Y)≤ Real.log (1-z):= by
  have hz1: 0<1-z:= by linarith
  have hY1: 0<1-Y:= by linarith
  have h:= Real.log_le_sub_one_of_pos (inv_pos.mpr hz1)
  rw [Real.log_inv] at h
  have he: (1-z)⁻¹-1=z/(1-z):= by field_simp; ring
  rw [he] at h
  have hh:=div_le_div_of_nonneg_left hz hY1 (by linarith: 1-Y≤1-z)
  calc
    -z/(1-Y) = -(z/(1-Y)):= by ring
    _ ≤ Real.log (1-z):= by linarith only [h,hh]
lemma norm_lower (p x Y: ℝ) (hz:0≤ y p x) (hy:y p x≤ Y) (hY:Y<1):
    Real.exp (-y p x/(2*(1-Y)))≤‖centered p x‖:= by
  have hz1: 0<1-y p x:= by linarith
  have hl:=log_lower (y p x) Y hz hy hY
  have hExp:=Real.exp_le_exp.mpr hl
  rw [Real.exp_log hz1] at hExp
  have hs: (Real.exp (-y p x/(2*(1-Y))))^2≤‖centered p x‖^2:= by
    rw [←Real.exp_nat_mul,centered_sq,←show y p x=4*p*(1-p)*Real.sin (x/2)^2 by rfl]
    have he: (2:ℝ)*(-y p x/(2*(1-Y)))=-y p x/(1-Y):= by field_simp [show 1-Y≠0 by linarith] <;> ring
    norm_num only [Nat.cast_ofNat]
    rw [he]
    exact hExp
  exact (sq_le_sq₀ (Real.exp_nonneg _) (norm_nonneg _)).mp hs
lemma prod_norm_upper (S: Finset ℕ) (p x: ℕ→ℝ):
    ‖∏ k∈S,centered (p k) (x k)‖≤ Real.exp (-(∑ k∈S,y (p k) (x k))/2):= by
  rw [norm_prod]
  calc
    _ ≤ ∏ k∈S,Real.exp (-y (p k) (x k)/2):= prod_le_prod (fun _ _=>norm_nonneg _) (fun _ _=>norm_upper _ _)
    _ = _:= by rw [←Real.exp_sum]; congr 1; rw [←sum_neg_distrib,sum_div]
lemma prod_norm_lower (S: Finset ℕ) (p x: ℕ→ℝ) (Y V: ℝ)
    (hY:Y<1) (hz:∀ k∈S,0≤ y (p k) (x k)) (hy:∀ k∈S,y (p k) (x k)≤ Y)
    (hV:∑ k∈S,y (p k) (x k)≤ V):
    Real.exp (-V/(2*(1-Y)))≤‖∏ k∈S,centered (p k) (x k)‖:= by
  rw [norm_prod]
  calc
    _ ≤ Real.exp (-(∑ k∈S,y (p k) (x k))/(2*(1-Y))):= by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = ∏ k∈S,Real.exp (-y (p k) (x k)/(2*(1-Y))):= by
      rw [←Real.exp_sum]; congr 1; rw [←sum_neg_distrib,sum_div]
    _ ≤ _:= prod_le_prod (fun _ _=>Real.exp_nonneg _) (fun k hk=>norm_lower _ _ Y (hz k hk) (hy k hk) hY)
end
end Z2x
namespace Z1u
open Real Complex Finset Z1s Z2x
noncomputable section
def unit (z: ℂ): ℂ:= ((‖z‖⁻¹:ℝ):ℂ)*z
lemma unit_norm (z:ℂ) (hz:z≠0): ‖unit z‖=1:= by
  unfold unit
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
lemma unit_scale (z:ℂ) (hz:z≠0): (‖z‖:ℂ)*unit z=z:= by
  unfold unit
  rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),Complex.ofReal_one,one_mul]
lemma u_re_eq (z:ℂ): (unit z).re=z.re/‖z‖:= by unfold unit; rw [Complex.re_ofReal_mul]; rw [div_eq_mul_inv]; ring
lemma u_im_eq (z:ℂ): (unit z).im=z.im/‖z‖:= by unfold unit; rw [Complex.im_ofReal_mul]; rw [div_eq_mul_inv]; ring
lemma unit_bound (z:ℂ) (R I: ℝ) (hR:0<R) (hr:R≤ z.re)
    (hRe:(3/4:ℝ)*‖z‖≤ z.re) (hI:|z.im|≤ I):
    ‖unit z-1‖≤1.1*(I/R):= by
  have hn: R≤‖z‖:=hr.trans (Complex.re_le_norm z)
  have hz: 0<‖z‖:=hR.trans_le hn
  have hne: z≠0:=norm_pos_iff.mp hz
  have hu: (3/4:ℝ)≤(unit z).re:= by rw [u_re_eq]; exact (le_div_iff₀ hz).mpr hRe
  have h:= Z1s.unit_dist (unit z) (unit_norm z hne) hu
  rw [u_im_eq,abs_div,abs_of_nonneg hz.le] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (div_le_div_of_nonneg_right hI hz.le).trans (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hI) hR hn)
lemma centered_re_good (p x Y:ℝ) (hp:0≤ p) (hp':p≤1) (hY:Y≤1/2) (hy:p*x^2≤ Y):
    1-Y/2≤(centered p x).re ∧ (3/4:ℝ)*‖centered p x‖≤(centered p x).re:= by
  have h:= centered_real_lower p x hp hp'
  have hn:= centered_norm p x hp hp'
  constructor
  · linarith
  · linarith
lemma centered_unit_bound (p x Y:ℝ) (hp:0≤ p) (hp':p≤1) (hY:Y≤1/2) (hy:p*x^2≤ Y):
    ‖unit (centered p x)-1‖≤1.1*(p*|x|^3/(6*(1-Y/2))):= by
  have h:=centered_re_good p x Y hp hp' hY hy
  have hI:= centered_im_upper p x hp hp'
  have hh:=unit_bound (centered p x) (1-Y/2) (p*|x|^3/6) (by linarith) h.1 h.2 hI
  have he: p*|x|^3/6/(1-Y/2)=p*|x|^3/(6*(1-Y/2)):= by field_simp [show 1-Y/2≠0 by linarith] <;> ring
  rwa [he] at hh
set_option maxRecDepth 10000 in
set_option maxHeartbeats 500000 in
lemma major_lower (S: Finset ℕ) (p x: ℕ→ℝ) (g: ℂ) (R I Y V W D: ℝ)
    (hR:0<R) (hr:R≤ g.re) (hRe:(3/4:ℝ)*‖g‖≤ g.re) (hI:|g.im|≤ I)
    (hp:∀ k∈S,0≤ p k) (hp':∀ k∈S,p k≤1)
    (hY:Y≤1/2) (hy:∀ k∈S,p k*(x k)^2≤ Y)
    (hV:∑ k∈S,p k*(x k)^2≤ V) (hW:∑ k∈S,p k*|x k|^3≤ W)
    (hD:1.1*(I/R+W/(6*(1-Y/2)))≤ D) (hD2:D^2≤2):
    R*Real.exp (-V/(2*(1-Y)))*(1-D^2/2)≤(g*∏ k∈S,centered (p k) (x k)).re:= by
  let z:=fun k=>centered (p k) (x k)
  have hg: g≠0:=norm_pos_iff.mp (hR.trans_le (hr.trans (Complex.re_le_norm _)))
  have hz: ∀ k∈S,z k≠0:= by
    intro k hk
    apply norm_pos_iff.mp
    have hh:= (centered_re_good (p k) (x k) Y (hp k hk) (hp' k hk) hY (hy k hk)).1
    have hpos: 0<(z k).re:= by dsimp[z]; linarith
    exact hpos.trans_le (Complex.re_le_norm _)
  let u:=fun k=>unit (z k)
  have hu: ∀ k∈S,‖u k‖=1:= fun k hk=>unit_norm _ (hz k hk)
  have hdist:= prod_dist S u (fun k hk=>(hu k hk).le)
  have hgdist:= unit_bound g R I hR hr hRe hI
  have hsum: (∑ k∈S,‖u k-1‖)≤1.1*(W/(6*(1-Y/2))):= by
    calc
      _ ≤ ∑ k∈S,1.1*(p k*|x k|^3/(6*(1-Y/2))):= by
        apply sum_le_sum; intro k hk; exact centered_unit_bound _ _ _ (hp k hk) (hp' k hk) hY (hy k hk)
      _ = 1.1*((∑ k∈S,p k*|x k|^3)/(6*(1-Y/2))):= by
        rw [Finset.sum_div,Finset.mul_sum]
      _ ≤ _:= mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hW (by linarith)) (by norm_num)
  let U:= unit g * ∏ k∈S,u k
  have hUn: ‖U‖=1:= by
    dsimp[U]
    rw [norm_mul,unit_norm _ hg,one_mul,norm_prod]
    apply Finset.prod_eq_one
    intro k hk
    exact hu k hk
  have hUd: ‖U-1‖≤ D:= by
    dsimp[U]
    rw [show unit g*(∏ k∈S,u k)-1=unit g*((∏ k∈S,u k)-1)+(unit g-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,unit_norm _ hg,one_mul]
    linarith only [hdist,hsum,hgdist,hD]
  have hUre: 1-D^2/2≤ U.re:= by
    rw [Z1s.unit_re U hUn]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hUd 2]
  have hamp: Real.exp (-V/(2*(1-Y)))≤∏ k∈S,‖z k‖:= by
    rw [←norm_prod]
    apply prod_norm_lower S p x Y V (by linarith)
    · exact fun k hk=>y_nonneg _ _ (hp k hk) (hp' k hk)
    · exact fun k hk=>(y_le _ _ (hp k hk) (hp' k hk)).trans (hy k hk)
    · exact (sum_le_sum (fun k hk=>y_le _ _ (hp k hk) (hp' k hk))).trans hV
  have hgn: R≤‖g‖:= hr.trans (Complex.re_le_norm g)
  have hAmp:= mul_le_mul hgn hamp (Real.exp_nonneg _) (norm_nonneg g)
  have heprod: (∏ k∈S,z k)=((∏ k∈S,‖z k‖):ℂ)*(∏ k∈S,u k):= by
    calc
      _ = ∏ k∈S,((‖z k‖:ℂ)*u k):= by
        apply prod_congr rfl; intro k hk; exact (unit_scale _ (hz k hk)).symm
      _ = _:= by rw [Finset.prod_mul_distrib] <;> push_cast
  have he: g*(∏ k∈S,z k)=((‖g‖*(∏ k∈S,‖z k‖):ℝ):ℂ)*U:= by
    calc
      _ = ((‖g‖:ℂ)*unit g)*(((∏ k∈S,‖z k‖):ℝ):ℂ)*(∏ k∈S,u k):= by rw [unit_scale g hg,heprod]; push_cast; ring
      _ = _:= by unfold U; push_cast; ring
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul hAmp hUre (by linarith) (by positivity)
end
end Z1u
namespace Z1t
open Finset Real Complex Set Z2j Z1s Z1m Z15 Z26 Z2a Z1u
noncomputable section
def sc (M:ℝ): ℝ:= M^2*Real.sqrt M
def u (M θ:ℝ): ℝ:= |θ| *sc M
lemma sc_pos (M:ℝ) (hM:0<M): 0<sc M:= by unfold sc; positivity
lemma u_nonneg (M θ:ℝ): 0≤ u M θ:= by unfold u sc; positivity
lemma u_sq (M θ:ℝ) (hM:0<M): (u M θ)^2=θ^2*M^5:= by
  unfold u sc
  rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt hM.le]
  ring
lemma u_cube (M θ:ℝ) (hM:0<M): (u M θ)^3/Real.sqrt M=|θ| ^3*M^7:= by
  unfold u sc
  rw [mul_pow,mul_pow,show (Real.sqrt M)^3=M*Real.sqrt M by rw [pow_succ,Real.sq_sqrt hM.le]]
  field_simp <;> ring
set_option maxHeartbeats 250000 in
lemma point4 (M θ:ℝ) (k:ℕ) (hM:0<M):
    p M k*((k:ℝ)^2*θ)^2≤0.542*(u M θ)^2/M:= by
  let x:ℝ:= (k:ℝ)/M
  have hx:0≤ x:= by dsimp[x]; positivity
  let a:ℝ:= Real.sqrt 2
  have hpeak: gauss 1 2 x≤ gauss 1 2 a:= by
    by_cases h:x≤ a
    · exact gauss_increasing 1 2 (by norm_num) (by decide) (by simpa[a] using (show x∈Set.Icc 0 a from ⟨hx,h⟩)) (by simp[a]) h
    · have hh: a≤ x:=le_of_lt (lt_of_not_ge h)
      exact gauss_decreasing 1 2 (by norm_num) (by decide) (by simp[a]) (by simpa[a] using hh) hh
  have hpeakval: gauss 1 2 a=4*Real.exp (-2):= by
    simpa [a,show (2:ℝ)^2=4 by norm_num] using gauss_peak 1 2 (by norm_num)
  rw [hpeakval] at hpeak
  have hg: gauss 1 2 x≤0.542:= by linarith only [hpeak,exp_neg_two_upper]
  have hp:=mul_le_mul_of_nonneg_right (p_exp_upper M k) (by positivity: 0≤((k:ℝ)^2*θ)^2)
  apply hp.trans
  have he: Real.exp (-(k:ℝ)^2/M^2)*((k:ℝ)^2*θ)^2=M^4*θ^2*gauss 1 2 x:= by
    unfold x gauss; norm_num
    rw [div_pow,div_pow,show -((k:ℝ)^2/M^2)=-(k:ℝ)^2/M^2 by ring]
    field_simp <;> ring
  rw [he,u_sq M θ hM]
  have hh:=mul_le_mul_of_nonneg_left hg (show 0≤ M^4*θ^2 by positivity)
  apply hh.trans_eq
  field_simp <;> ring
lemma scaled_sum2 (M θ C: ℝ) (K:ℕ) (hM:0<M)
    (h: (∑ k∈Icc 1 K,p M k*(k:ℝ)^4)≤ C*M^5):
    (∑ k∈Icc 1 K,p M k*((k:ℝ)^2*θ)^2)≤ C*(u M θ)^2:= by
  have he: (∑ k∈Icc 1 K,p M k*((k:ℝ)^2*θ)^2)=θ^2*(∑ k∈Icc 1 K,p M k*(k:ℝ)^4):= by
    rw [Finset.mul_sum]; apply sum_congr rfl; intro k hk; ring
  rw [he,u_sq M θ hM]
  have hh:=mul_le_mul_of_nonneg_left h (sq_nonneg θ)
  apply hh.trans_eq; ring
lemma scaled_sum3 (M θ C: ℝ) (K:ℕ) (hM:0<M)
    (h: (∑ k∈Icc 1 K,p M k*(k:ℝ)^6)≤ C*M^7):
    (∑ k∈Icc 1 K,p M k*|((k:ℝ)^2*θ)|^3)≤ C*(u M θ)^3/Real.sqrt M:= by
  have he: (∑ k∈Icc 1 K,p M k*|((k:ℝ)^2*θ)|^3)=|θ| ^3*(∑ k∈Icc 1 K,p M k*(k:ℝ)^6):= by
    rw [Finset.mul_sum]; apply sum_congr rfl; intro k hk; rw [abs_mul,abs_of_nonneg (by positivity: 0≤(k:ℝ)^2)]; ring
  rw [he,mul_div_assoc,u_cube M θ hM]
  have hh:=mul_le_mul_of_nonneg_left h (show 0≤|θ| ^3 by positivity)
  apply hh.trans_eq; ring
def factor (M θ:ℝ): ℂ:= 1-(r M:ℂ)*E θ
lemma r_le_one (M:ℝ): r M≤1:= by unfold r; exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg M))
lemma r_pos (M:ℝ): 0<r M:= by unfold r; positivity
lemma one_sub_r_upper (M:ℝ) (hM:0<M): 1-r M≤1/M^2:= by
  unfold r
  rw [show -1/M^2=-(1/M^2) by ring]
  have h:=Real.add_one_le_exp (-(1/M^2):ℝ)
  linarith only [h]
lemma one_sub_r_lower (M:ℝ) (hM:0<M): (1/M^2)/(1+1/M^2)≤1-r M:= by
  have h:= Real.add_one_le_exp (1/M^2)
  have he: r M≤1/(1+1/M^2):= by
    unfold r
    rw [show -1/M^2=-(1/M^2) by ring,Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity) (by linarith)
  have hh: (1/M^2)/(1+1/M^2)=1-1/(1+1/M^2):= by field_simp <;> ring
  rw [hh]; linarith
lemma factor_re (M θ:ℝ): 1-r M≤(factor M θ).re:= by
  unfold factor; simp [Complex.mul_re,E_re]
  have h:=mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (r_pos M).le
  linarith
lemma factor_im (M θ:ℝ): |(factor M θ).im|≤|θ|:= by
  unfold factor
  simp [Complex.mul_im,E_im,abs_mul,abs_of_nonneg (r_pos M).le]
  calc
    _ ≤ r M*|θ|:= mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=θ)) (r_pos M).le
    _ ≤ |θ|:= by simpa using mul_le_mul_of_nonneg_right (r_le_one M) (abs_nonneg θ)
lemma factor_norm (M θ:ℝ) (hM:0<M): ‖factor M θ‖≤1/M^2+|θ|:= by
  unfold factor
  rw [show (1:ℂ)-(r M:ℂ)*E θ=((1-r M:ℝ):ℂ)+(r M:ℂ)*(1-E θ) by push_cast; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith [r_le_one M]: 0≤1-r M),abs_of_nonneg (r_pos M).le]
  have hE: ‖1-E θ‖≤|θ|:= by
    rw [norm_sub_rev]; unfold E; rw [mul_comm]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num: (0:ℝ)≤2)]
    have hh:=mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=θ/2)) (by norm_num: (0:ℝ)≤2)
    rw [abs_div,abs_of_nonneg (by norm_num: (0:ℝ)≤2)] at hh
    linarith only [hh]
  have hmul:=mul_le_mul_of_nonneg_left hE (r_pos M).le
  have hmul':= mul_le_mul_of_nonneg_right (r_le_one M) (abs_nonneg θ)
  linarith only [one_sub_r_upper M hM,hmul,hmul']
end
end Z1t
namespace Z1v
open Finset Real Complex Z2j Z1s Z2a Z1u Z1t
noncomputable section
def dd (eta s C6 delta v:ℝ): ℝ:= 1.1*(v/(eta*s)+C6*v^3/(6*delta*s))
lemma dd_nonneg (eta s C6 delta v:ℝ) (he:0<eta) (hs:0<s) (hC:0≤ C6) (hd:0<delta) (hv:0≤ v):
    0≤ dd eta s C6 delta v:= by unfold dd; positivity
lemma dd_mono (eta s C6 delta v U:ℝ) (he:0<eta) (hs:0<s) (hC:0≤ C6) (hd:0<delta) (hv:0≤ v) (h: v≤ U):
    dd eta s C6 delta v≤ dd eta s C6 delta U:= by unfold dd; gcongr
lemma real_lower (M θ eta:ℝ) (hM:0<M) (h:eta*(1+1/M^2)≤1): eta/M^2≤(factor M θ).re:= by
  have hh: eta≤1/(1+1/M^2):= (le_div_iff₀ (by positivity)).mpr h
  have hh':= mul_le_mul_of_nonneg_left hh (show 0≤1/M^2 by positivity)
  have h': eta/M^2≤(1/M^2)/(1+1/M^2):= by
    have he: (1/M^2)*eta=eta/M^2:= by ring
    have he': (1/M^2)*(1/(1+1/M^2))=(1/M^2)/(1+1/M^2):= by ring
    rwa [he,he'] at hh'
  exact h'.trans ((one_sub_r_lower M hM).trans (factor_re M θ))
lemma theta_bound (M θ s v:ℝ) (hM:0<M) (hs:0<s) (hS:s≤ Real.sqrt M) (hv:u M θ≤ v):
    |θ|≤ v/(M^2*s):= by
  apply (le_div_iff₀ (by positivity)).mpr
  have hh:=mul_le_mul_of_nonneg_left hS (show 0≤|θ| *M^2 by positivity)
  unfold u sc at hv
  nlinarith only [hh,hv]
lemma ratio_bound (M θ eta s:ℝ) (hM:0<M) (he:0<eta) (hs:0<s) (hS:s≤ Real.sqrt M):
    |θ|/(eta/M^2)≤ u M θ/(eta*s):= by
  have hh:=theta_bound M θ s (u M θ) hM hs hS le_rfl
  have hmul:=mul_le_mul_of_nonneg_right hh (show 0≤ M^2/eta by positivity)
  have heL: |θ| * (M^2/eta)=|θ|/(eta/M^2):= by field_simp <;> ring
  have heR: u M θ/(M^2*s)*(M^2/eta)=u M θ/(eta*s):= by field_simp <;> ring
  rwa [heL,heR] at hmul
set_option maxHeartbeats 250000 in
lemma major_generic (M θ eta s Y C4 C6 delta U c:ℝ) (K:ℕ)
    (hM:0<M) (he:0<eta) (hs:0<s) (hS:s≤ Real.sqrt M) (hU:u M θ≤ U)
    (hEta:eta*(1+1/M^2)≤1) (hG:(3/4:ℝ)*(1+U/s)≤ eta)
    (hY:Y≤1/2) (hpoint:0.542*U^2/M≤ Y)
    (hC4:0≤ C4) (hC6:0≤ C6) (hd:0<delta) (hdY:delta≤1-Y/2)
    (hc:C4/(2*(1-Y))≤ c)
    (hD:(dd eta s C6 delta U)^2≤2)
    (h4:(∑ k∈Icc 1 K,p M k*(k:ℝ)^4)≤ C4*M^5)
    (h6:(∑ k∈Icc 1 K,p M k*(k:ℝ)^6)≤ C6*M^7):
    (eta/M^2)*Real.exp (-c*(u M θ)^2)*(1-(dd eta s C6 delta (u M θ))^2/2)≤(G M K θ).re:= by
  let v:=u M θ
  have hv:0≤ v:=u_nonneg _ _
  have hU0:0≤ U:=hv.trans hU
  let R:=eta/M^2
  let V:=C4*v^2
  let W:=C6*v^3/s
  let D:=dd eta s C6 delta v
  let g:=factor M θ
  have hR:0<R:=by dsimp[R]; positivity
  have hr:R≤ g.re:=real_lower M θ eta hM hEta
  have hI:|g.im|≤|θ|:=factor_im M θ
  have hRe:(3/4:ℝ)*‖g‖≤ g.re:= by
    have hn:=factor_norm M θ hM
    have ht:=theta_bound M θ s U hM hs hS hU
    have hm:=mul_le_mul_of_nonneg_left hG (show 0≤1/M^2 by positivity)
    have hsum: (3/4:ℝ)*(1/M^2+|θ|)≤ eta/M^2:= by
      have hh:=mul_le_mul_of_nonneg_left ht (by norm_num:(0:ℝ)≤3/4)
      have heq: (3/4:ℝ)*(1/M^2+U/(M^2*s))=(1/M^2)*((3/4)*(1+U/s)):= by field_simp <;> ring
      rw [←heq,show (1/M^2)*eta=eta/M^2 by ring] at hm
      linarith
    exact (mul_le_mul_of_nonneg_left hn (by norm_num)).trans (hsum.trans hr)
  have hy: ∀ k∈Icc 1 K,p M k*((k:ℝ)^2*θ)^2≤ Y:= by
    intro k hk
    apply (point4 M θ k hM).trans
    have hsq:=pow_le_pow_left₀ hv hU 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hM.le).trans hpoint
  have hV: (∑ k∈Icc 1 K,p M k*((k:ℝ)^2*θ)^2)≤ V:=scaled_sum2 M θ C4 K hM h4
  have hW: (∑ k∈Icc 1 K,p M k*|((k:ℝ)^2*θ)|^3)≤ W:=
    (scaled_sum3 M θ C6 K hM h6).trans (div_le_div_of_nonneg_left (by positivity) hs hS)
  have hDD: 1.1*(|θ|/R+W/(6*(1-Y/2)))≤ D:= by
    unfold D dd
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add (ratio_bound M θ eta s hM he hs hS)
    have hden: 6*delta≤6*(1-Y/2):= by linarith
    have hdpos: 0<6*delta:= by positivity
    have hW0:0≤ W:=by dsimp[W]; positivity
    have hh:=div_le_div_of_nonneg_left hW0 hdpos hden
    have hEq: W/(6*delta)=C6*v^3/(6*delta*s):= by dsimp [W]; ring
    rw [hEq] at hh
    exact hh
  have hD2: D^2≤2:= (pow_le_pow_left₀ (dd_nonneg eta s C6 delta v he hs hC6 hd hv) (dd_mono eta s C6 delta v U he hs hC6 hd hv hU) 2).trans hD
  have hmain:= major_lower (Icc 1 K) (p M) (fun k=>(k:ℝ)^2*θ) g R |θ| Y V W D
    hR hr hRe hI (fun k _=>(p_pos M k).le) (fun k _=>(p_half M k).trans (by norm_num)) hY hy hV hW hDD hD2
  change _≤(g*∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)).re
  apply le_trans _ hmain
  have heExp: Real.exp (-c*v^2)≤ Real.exp (-V/(2*(1-Y))):= by
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right hc (sq_nonneg v)
    dsimp[V]
    have hpos: 0<2*(1-Y):= by linarith
    have heq: C4*v^2/(2*(1-Y))=(C4/(2*(1-Y)))*v^2:= by ring
    rw [neg_div,heq]
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heExp hR.le) (by linarith)
end
end Z1v
namespace Z1x
def ddQ (eta s C6 delta v: Rat): Rat:= 11/10*(v/(eta*s)+C6*v^3/(6*delta*s))
def FQ (eta s C6 delta c v: Rat): Rat:= eta*(1-c*v^2/16)^16*(1-ddQ eta s C6 delta v^2/2)
def sumF (eta s C6 delta c: Rat) (N q: Nat): Rat:=
  ((List.range N).map (fun i=>FQ eta s C6 delta c ((i+1:Nat)/ (q:Rat)))).foldl (·+·) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallNum: (269:Rat)/100 < sumF (9997/10000) 8 (1686/1000) (973/1000) (356/1000) 80 32/16:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem largeNum: (276:Rat)/100 < sumF (99998/100000) 15 (167/100) (985/1000) (346/1000) 28 8/4:= by decide +kernel
end Z1x
namespace Z1w
open Finset Real Set MeasureTheory Z2c Z1x
open scoped Interval
noncomputable section
def dd (eta s C6 delta v: ℝ): ℝ:= 1.1*(v/(eta*s)+C6*v^3/(6*delta*s))
def F (eta s C6 delta c v: ℝ): ℝ:= eta*Real.exp (-c*v^2)*(1-dd eta s C6 delta v^2/2)
lemma dd_nonneg (eta s C6 delta v:ℝ) (he:0<eta) (hs:0<s) (hC:0≤ C6) (hd:0<delta) (hv:0≤ v):
    0≤ dd eta s C6 delta v:= by unfold dd; positivity
lemma dd_mono (eta s C6 delta v U:ℝ) (he:0<eta) (hs:0<s) (hC:0≤ C6) (hd:0<delta) (hv:0≤ v) (h:v≤ U):
    dd eta s C6 delta v≤ dd eta s C6 delta U:= by unfold dd; gcongr
lemma exp_lower (x:ℝ) (hx:0≤ x) (hx':x≤16): (1-x/16)^16≤ Real.exp (-x):= by
  have h:=Real.add_one_le_exp (-x/16)
  have h': 1-x/16≤ Real.exp (-x/16):= by linarith
  have hp:=pow_le_pow_left₀ (by linarith: 0≤1-x/16) h' 16
  rw [←Real.exp_nat_mul,Nat.cast_ofNat,show (16:ℝ)*(-x/16)=-x by ring] at hp
  exact hp
lemma F_antitone (eta s C6 delta c U x y:ℝ) (he:0<eta) (hs:0<s) (hC:0≤ C6) (hd:0<delta) (hc:0≤ c)
    (hx:0≤ x) (hxy:x≤ y) (hy:y≤ U) (hD:(dd eta s C6 delta U)^2≤2):
    F eta s C6 delta c y≤ F eta s C6 delta c x:= by
  have h1:= Real.exp_le_exp.mpr (show -c*y^2≤-c*x^2 by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hc])
  have hh:= pow_le_pow_left₀ (dd_nonneg eta s C6 delta x he hs hC hd hx) (dd_mono eta s C6 delta x y he hs hC hd hx hxy) 2
  have hh2:= pow_le_pow_left₀ (dd_nonneg eta s C6 delta y he hs hC hd (hx.trans hxy)) (dd_mono eta s C6 delta y U he hs hC hd (hx.trans hxy) hy) 2
  unfold F
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 he.le) (by linarith only [hh]) (by linarith only [hh2,hD]) (by positivity)
lemma dd_cast (eta s C6 delta v:Rat): (ddQ eta s C6 delta v:ℝ)=dd eta s C6 delta v:= by
  unfold ddQ dd; push_cast; ring
lemma F_cast (eta s C6 delta c v:Rat):
    (FQ eta s C6 delta c v:ℝ)=(eta:ℝ)*(1-(c:ℝ)*(v:ℝ)^2/16)^16*(1-dd eta s C6 delta v^2/2):= by
  unfold FQ; push_cast; rw [dd_cast]
lemma FQ_lower (eta s C6 delta c v:Rat) (U:ℝ) (he:0<(eta:ℝ)) (hs:0<(s:ℝ)) (hC:0≤(C6:ℝ)) (hd:0<(delta:ℝ)) (hc:0≤(c:ℝ))
    (hv:0≤(v:ℝ)) (hU:(v:ℝ)≤ U) (hD:(dd eta s C6 delta U)^2≤2) (hCU:(c:ℝ)*U^2≤16):
    (FQ eta s C6 delta c v:ℝ)≤ F eta s C6 delta c v:= by
  have hx: 0≤(c:ℝ)*(v:ℝ)^2:= by positivity
  have hx': (c:ℝ)*(v:ℝ)^2≤16:= (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hU 2) hc).trans hCU
  have ha:=exp_lower ((c:ℝ)*(v:ℝ)^2) hx hx'
  have hb:= pow_le_pow_left₀ (dd_nonneg eta s C6 delta v he hs hC hd hv) (dd_mono eta s C6 delta v U he hs hC hd hv hU) 2
  rw [F_cast]; unfold F
  rw [←neg_mul] at ha
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha he.le) (by linarith only [hb,hD])
lemma sumF_eq (eta s C6 delta c: Rat) (N q:ℕ): sumF eta s C6 delta c N q=∑ i∈range N,FQ eta s C6 delta c ((i+1:ℕ)/(q:Rat)):= by
  induction N with
  | zero => simp[sumF]
  | succ N ih =>
    unfold sumF at *
    rw [List.range_succ,List.map_append,List.foldl_append,Finset.sum_range_succ]
    simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]
    rw [ih]
set_option maxHeartbeats 500000 in
lemma integral_lower (eta s C6 delta c L:Rat) (N q:ℕ) (hq:0<q)
    (he:0<(eta:ℝ)) (hs:0<(s:ℝ)) (hC:0≤(C6:ℝ)) (hd:0<(delta:ℝ)) (hc:0≤(c:ℝ))
    (hD:(dd eta s C6 delta ((N:ℝ)/q))^2≤2) (hCU:(c:ℝ)*((N:ℝ)/q)^2≤16)
    (hnum:L<sumF eta s C6 delta c N q/q): (L:ℝ)<∫ v in 0..(N:ℝ)/q,F eta s C6 delta c v:= by
  let pts: ℕ→ℝ:= fun i=>(i:ℝ)/q
  let rate: ℕ→ℝ:= fun i=>(FQ eta s C6 delta c ((i+1:ℕ)/(q:Rat)):ℝ)
  have hcont: Continuous (F eta s C6 delta c):= by unfold F dd; fun_prop
  have hm: ∀ i<N,pts i≤ pts (i+1):= by intro i hi; dsimp[pts]; gcongr; omega
  have hr: ∀ i<N,∀ x∈Icc (pts i) (pts (i+1)),rate i≤ F eta s C6 delta c x:= by
    intro i hi x hx
    let v:Rat:=((i+1:ℕ)/(q:Rat))
    have heq: (v:ℝ)=pts (i+1):= by dsimp[v,pts]; push_cast; rfl
    have hv:0≤(v:ℝ):= by rw [heq]; dsimp[pts]; positivity
    have hU: (v:ℝ)≤(N:ℝ)/q:= by rw [heq]; dsimp[pts]; gcongr; omega
    have h:= FQ_lower eta s C6 delta c v ((N:ℝ)/q) he hs hC hd hc hv hU hD hCU
    rw [heq] at h
    apply h.trans
    have h0: 0≤ pts i:= by dsimp[pts]; positivity
    exact F_antitone _ _ _ _ _ _ x (pts (i+1)) he hs hC hd hc (h0.trans hx.1) hx.2 (heq ▸ hU) hD
  have hp:= partition_lower _ pts rate N hcont hm hr
  have hwidth (i:ℕ): pts (i+1)-pts i=1/(q:ℝ):= by dsimp[pts]; push_cast; ring
  simp_rw [hwidth,←Finset.sum_mul] at hp
  have hnum': (L:ℝ)<((sumF eta s C6 delta c N q/q:Rat):ℝ):= by exact_mod_cast hnum
  rw [sumF_eq] at hnum'
  push_cast at hnum'
  dsimp[rate] at hp
  have hp0:pts 0=0:=by simp[pts]
  rw [hp0] at hp
  rw [div_eq_mul_one_div] at hnum'
  simp only [Nat.cast_add,Nat.cast_one,pts] at hp
  exact hnum'.trans_le hp
end
end Z1w
namespace Z1y
open Real Complex Set MeasureTheory Z1t Z1v Z2a Z26
open scoped Interval
noncomputable section
lemma small_point (M θ:ℝ) (K:ℕ) (hM:64≤ M) (hu:u M θ≤2.5):
    (0.9997/M^2)*Real.exp (-0.356*(u M θ)^2)*(1-Z1v.dd 0.9997 8 1.686 0.973 (u M θ)^2/2)≤(G M K θ).re:= by
  have hM0:0<M:=by linarith
  have hs: 8≤ Real.sqrt M:= by rw [←Real.sqrt_sq (by norm_num: (0:ℝ)≤8)]; exact Real.sqrt_le_sqrt (by linarith)
  have hm2: (4096:ℝ)≤ M^2:= by nlinarith [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤64) hM 2]
  have ht: 1/M^2≤1/4096:= one_div_le_one_div_of_le (by norm_num) hm2
  have he: (0.9997:ℝ)*(1+1/M^2)≤1:= by linarith only [ht]
  have hpoint: (0.542:ℝ)*2.5^2/M≤0.053:= (div_le_iff₀ hM0).mpr (by linarith)
  exact major_generic M θ 0.9997 8 0.053 0.674 1.686 0.973 2.5 0.356 K hM0 (by norm_num) (by norm_num) hs hu
    he (by norm_num) (by norm_num) hpoint (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Z1v.dd]) (moment4_small M K hM) (moment6_small M K hM)
lemma large_point (M θ:ℝ) (K:ℕ) (hM:225≤ M) (hu:u M θ≤3.5):
    (0.99998/M^2)*Real.exp (-0.346*(u M θ)^2)*(1-Z1v.dd 0.99998 15 1.67 0.985 (u M θ)^2/2)≤(G M K θ).re:= by
  have hM0:0<M:=by linarith
  have hs: 15≤ Real.sqrt M:= by rw [←Real.sqrt_sq (by norm_num: (0:ℝ)≤15)]; exact Real.sqrt_le_sqrt (by linarith)
  have hm2: (50625:ℝ)≤ M^2:= by nlinarith [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤225) hM 2]
  have ht: 1/M^2≤1/50625:= one_div_le_one_div_of_le (by norm_num) hm2
  have he: (0.99998:ℝ)*(1+1/M^2)≤1:= by linarith only [ht]
  have hpoint: (0.542:ℝ)*3.5^2/M≤0.03:= (div_le_iff₀ hM0).mpr (by linarith)
  exact major_generic M θ 0.99998 15 0.03 0.67 1.67 0.985 3.5 0.346 K hM0 (by norm_num) (by norm_num) hs hu
    he (by norm_num) (by norm_num) hpoint (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Z1v.dd]) (moment4_large M K hM) (moment6_large M K hM)
lemma small_num_integral: (1.345:ℝ)<∫ v in 0..2.5,Z1w.F 0.9997 8 1.686 0.973 0.356 v:= by
  have hn: (1345:Rat)/1000 < Z1x.sumF (9997/10000) 8 (1686/1000) (973/1000) (356/1000) 80 32/32:= by
    linarith only [Z1x.smallNum]
  have h:= Z1w.integral_lower (9997/10000) 8 (1686/1000) (973/1000) (356/1000) (1345/1000) 80 32 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Z1w.dd]) (by norm_num) hn
  convert h using 1 <;> norm_num
lemma large_num_integral: (1.38:ℝ)<∫ v in 0..3.5,Z1w.F 0.99998 15 1.67 0.985 0.346 v:= by
  have hn: (138:Rat)/100 < Z1x.sumF (99998/100000) 15 (167/100) (985/1000) (346/1000) 28 8/8:= by
    linarith only [Z1x.largeNum]
  have h:= Z1w.integral_lower (99998/100000) 15 (167/100) (985/1000) (346/1000) (138/100) 28 8 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Z1w.dd]) (by norm_num) hn
  convert h using 1 <;> norm_num
set_option maxHeartbeats 250000 in
lemma integrate_major (M U c: ℝ) (K: ℕ) (hM:0<M) (hU:0≤ U)
    (F: ℝ→ℝ) (hF:Continuous F)
    (hpt: ∀ θ≥0,u M θ≤ U → (1/M^2)*F (u M θ)≤(G M K θ).re)
    (hi:c<∫ v in 0..U,F v): c<(M^2*sc M)*(∫ θ in 0..U/sc M,(G M K θ).re):= by
  have hs:= sc_pos M hM
  have hT: 0≤ U/sc M:= by positivity
  have hh (θ:ℝ) (hθ:θ∈Icc 0 (U/sc M)): (1/M^2)*F (θ*sc M)≤(G M K θ).re:= by
    have he: u M θ=θ*sc M:= by unfold u; rw [abs_of_nonneg hθ.1]
    have h:=hpt θ hθ.1 (by rw [he]; exact (le_div_iff₀ hs).mp hθ.2)
    rwa [he] at h
  have hcont: Continuous (fun θ:ℝ=>(1/M^2)*F (θ*sc M)):= by fun_prop
  have hmono:=intervalIntegral.integral_mono_on (μ:=volume) hT (hcont.intervalIntegrable _ _) ((G_re_cont M K).intervalIntegrable _ _) hh
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_right _ hs.ne',zero_mul,div_mul_cancel₀ _ hs.ne',smul_eq_mul] at hmono
  have hmul:= mul_le_mul_of_nonneg_left hmono (show 0≤ M^2*sc M by positivity)
  have he: (M^2*sc M)*(1/M^2*((sc M)⁻¹*∫ v in 0..U,F v))=(∫ v in 0..U,F v):= by field_simp [hs.ne',hM.ne'] <;> ring
  rw [he] at hmul
  exact hi.trans_le hmul
end
end Z1y
namespace Z2e
open Real Complex Set MeasureTheory Z1t Z1v Z1y Z2a
open scoped Interval
noncomputable section
set_option maxHeartbeats 500000 in
lemma positive_from_bounds (M:ℝ) (K:ℕ) (U c d:ℝ) (hM:0<M) (hU:0≤ U)
    (hUπ:U/sc M≤ Real.pi) (hcd:d<c)
    (hm:c<(M^2*sc M)*(∫ θ in 0..U/sc M,(G M K θ).re))
    (ht:(M^2*sc M)*(∫ θ in U/sc M..Real.pi,‖G M K θ‖)≤ d):
    0<∫ θ in 0..Real.pi,(G M K θ).re:= by
  have hS:0<M^2*sc M:=by unfold sc; positivity
  have hmono: (∫ θ in U/sc M..Real.pi,-‖G M K θ‖)≤∫ θ in U/sc M..Real.pi,(G M K θ).re:= by
    apply intervalIntegral.integral_mono_on hUπ ((G_norm_cont M K).neg.intervalIntegrable _ _) ((G_re_cont M K).intervalIntegrable _ _)
    exact fun θ _=>(abs_le.mp (Complex.abs_re_le_norm _)).1
  rw [intervalIntegral.integral_neg] at hmono
  have htail:=mul_le_mul_of_nonneg_left hmono hS.le
  have hsplit:= intervalIntegral.integral_add_adjacent_intervals (μ:=volume) ((G_re_cont M K).intervalIntegrable 0 (U/sc M)) ((G_re_cont M K).intervalIntegrable (U/sc M) Real.pi)
  have hpos: 0<(M^2*sc M)*(∫ θ in 0..Real.pi,(G M K θ).re):= by
    rw [←hsplit,mul_add]
    linarith only [hm,ht,htail,hcd]
  exact pos_of_mul_pos_left (by simpa only [mul_comm] using hpos) hS.le
lemma small_major (M:ℝ) (K:ℕ) (hM:64≤ M):
    (1.345:ℝ)<(M^2*sc M)*(∫ θ in 0..2.5/sc M,(G M K θ).re):= by
  have hM0:0<M:=by linarith
  apply integrate_major M 2.5 1.345 K hM0 (by norm_num) (Z1w.F 0.9997 8 1.686 0.973 0.356)
  · unfold Z1w.F Z1w.dd
    fun_prop
  · intro θ hθ hu
    have h:=small_point M θ K hM hu
    unfold Z1w.F Z1w.dd
    unfold Z1v.dd at h
    convert h using 1 <;> ring
  · exact small_num_integral
lemma large_major (M:ℝ) (K:ℕ) (hM:225≤ M):
    (1.38:ℝ)<(M^2*sc M)*(∫ θ in 0..3.5/sc M,(G M K θ).re):= by
  have hM0:0<M:=by linarith
  apply integrate_major M 3.5 1.38 K hM0 (by norm_num) (Z1w.F 0.99998 15 1.67 0.985 0.346)
  · unfold Z1w.F Z1w.dd
    fun_prop
  · intro θ hθ hu
    have h:=large_point M θ K hM hu
    unfold Z1w.F Z1w.dd
    unfold Z1v.dd at h
    convert h using 1 <;> ring
  · exact large_num_integral
lemma positive_small (M:ℝ) (K:ℕ) (hM:64≤ M)
    (ht:(M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤1.335):
    0<∫ θ in 0..Real.pi,(G M K θ).re:= by
  have hM0:0<M:=by linarith
  have hsc: 1 ≤ sc M:= by
    unfold sc
    have h1: 1≤ Real.sqrt M:= by
      rw [←Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2: 1≤ M^2:= by nlinarith
    have hh:= mul_le_mul h2 h1 (by norm_num: (0:ℝ)≤1) (by positivity: 0≤ M^2)
    nlinarith only [hh]
  have hπ:2.5/sc M≤ Real.pi:= by
    have h:=div_le_div_of_nonneg_left (by norm_num:(0:ℝ)≤2.5) (by norm_num:(0:ℝ)<1) hsc
    linarith [Real.pi_gt_three]
  exact positive_from_bounds M K 2.5 1.345 1.335 hM0 (by norm_num) hπ (by norm_num) (small_major M K hM) ht
lemma positive_large (M:ℝ) (K:ℕ) (hM:225≤ M)
    (ht:(M^2*sc M)*(∫ θ in 3.5/sc M..Real.pi,‖G M K θ‖)≤1.35):
    0<∫ θ in 0..Real.pi,(G M K θ).re:= by
  have hM0:0<M:=by linarith
  have hsc: 2 ≤ sc M:= by
    unfold sc
    have h1: 1≤ Real.sqrt M:= by
      rw [←Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2: 2≤ M^2:= by nlinarith
    have hh:= mul_le_mul h2 h1 (by norm_num: (0:ℝ)≤1) (by positivity: 0≤ M^2)
    nlinarith only [hh]
  have hπ:3.5/sc M≤ Real.pi:= by
    have h:=div_le_div_of_nonneg_left (by norm_num:(0:ℝ)≤3.5) (by norm_num:(0:ℝ)<2) hsc
    linarith [Real.pi_gt_three]
  exact positive_from_bounds M K 3.5 1.38 1.35 hM0 (by norm_num) hπ (by norm_num) (large_major M K hM) ht
end
end Z2e
namespace Z35
def ptab: Nat→Nat
| 0=>4843 | 1=>4378 | 2=>3628 | 3=>2687 | 4=>1729 | 5=>949 | 6=>442 | 7=>177 | 8=>61 | 9=>18 | _=>0
def qvar (j:Nat): Nat:= ptab j*(10000-ptab j)
def delta (N j:Nat):Nat:= qvar j-(if j+1<N then qvar (j+1) else 0)
def expCert (j:Nat): Bool:=
  decide ((ptab j:Rat)*(1+1/(1-((j+1:Nat):Rat)^2/(16*512))^512)≤10000)
def base (N:Nat): Rat:=
  ((List.range N).map fun j=>(delta N j:Rat)/100000000*
      (((j+1:Nat):Rat)^5/(4^5*5)-((j+1:Nat):Rat)^4/(4^4*225))).foldl (·+·) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exp_checked: (List.range 10).all expCert=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base8: (300/1000:Rat) < base 8:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base10: (346/1000:Rat) < base 10:= by decide +kernel
end Z35
namespace Z34
open Real Finset Z2j Z35
noncomputable section
def edge (M:ℝ) (j:ℕ):ℕ:= ⌊((j+1:ℕ):ℝ)*M/4⌋₊
lemma exp_upper512 (x:ℝ) (hx:0≤ x) (hx':x<512):
    Real.exp x≤ 1/(1-x/512)^512:= by
  have h:= Real.add_one_le_exp (-x/512)
  have h': 1-x/512≤ Real.exp (-x/512):= by linarith
  have hh: 0<1-x/512:= by linarith
  have hl:= pow_le_pow_left₀ hh.le h' 512
  rw [←Real.exp_nat_mul,show ((512:ℕ):ℝ)*(-x/512)=-x by push_cast; ring,Real.exp_neg] at hl
  apply (le_div_iff₀ (pow_pos hh 512)).mpr
  have hmul:=mul_le_mul_of_nonneg_right hl (Real.exp_nonneg x)
  rw [inv_mul_cancel₀ (Real.exp_ne_zero x),mul_comm] at hmul
  exact hmul
end
end Z34
namespace Z34
open Real Finset Z2j Z35
noncomputable section
set_option maxHeartbeats 250000 in
lemma ptab_lower (M:ℝ) (k j:ℕ) (hM:0<M) (hj:j<10) (hk:k≤ edge M j):
    (ptab j:ℝ)/10000≤ p M k:= by
  have hke:(k:ℝ)≤((j+1:ℕ):ℝ)*M/4:= (by exact_mod_cast hk: (k:ℝ)≤ edge M j).trans (Nat.floor_le (by positivity))
  have hx: (k:ℝ)/M≤((j+1:ℕ):ℝ)/4:= by
    apply (div_le_iff₀ hM).mpr
    rw [div_mul_eq_mul_div]; exact hke
  have hx2: (k:ℝ)^2/M^2≤(((j+1:ℕ):ℝ)/4)^2:= by rw [←div_pow]; exact pow_le_pow_left₀ (by positivity) hx 2
  have hjR: ((j+1:ℕ):ℝ)≤ 10:=by exact_mod_cast (show j+1≤ 10 by omega)
  have ht: (((j+1:ℕ):ℝ)/4)^2<512:= by nlinarith [pow_le_pow_left₀ (by positivity: 0≤((j+1:ℕ):ℝ)/4) (show ((j+1:ℕ):ℝ)/4≤ 2.5 by linarith) 2]
  have he:= (Real.exp_le_exp.mpr hx2).trans (exp_upper512 _ (by positivity) ht)
  have hcert:= of_decide_eq_true (List.all_eq_true.mp exp_checked j (List.mem_range.mpr hj))
  have hcert': (ptab j:ℝ)*(1+1/(1-(((j+1:ℕ):ℝ)/4)^2/512)^512)≤ 10000:= by
    change (ptab j:Rat)*(1+1/(1-((j+1:Nat):Rat)^2/(16*512))^512)≤ 10000 at hcert
    have h: (ptab j:ℝ)*(1+1/(1-((j+1:Nat):ℝ)^2/(16*512))^512)≤ 10000:= by
      have hc: (((ptab j:Rat)*(1+1/(1-((j+1:Nat):Rat)^2/(16*512))^512):Rat):ℝ) ≤ ((10000:Rat):ℝ):= Rat.cast_le.mpr hcert
      push_cast at hc
      simpa only [Nat.cast_add,Nat.cast_one] using hc
    have heq: ((j+1:Nat):ℝ)^2/(16*512)=(((j+1:Nat):ℝ)/4)^2/512:= by ring
    rwa [heq] at h
  unfold p
  apply (le_div_iff₀ (by positivity)).mpr
  have hh:= mul_le_mul_of_nonneg_left (show 1+Real.exp ((k:ℝ)^2/M^2)≤ 1+1/(1-(((j+1:ℕ):ℝ)/4)^2/512)^512 from add_le_add_right he 1) (show (0:ℝ)≤ ptab j by positivity)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by norm_num: (0:ℝ)<10000)).mpr
  simpa only [one_mul] using hh.trans hcert'
end
end Z34
namespace Z34
open Real Finset Z2j Z35
noncomputable section
lemma pvar_bin (M:ℝ) (k j:ℕ) (hM:0<M) (hj:j<10) (hk:k≤ edge M j):
    (qvar j:ℝ)/100000000≤ p M k*(1-p M k):= by
  have hh:=ptab_lower M k j hM hj hk
  have htab:ptab j≤ 10000:= by interval_cases j <;> decide
  have he: (qvar j:ℝ)/100000000=((ptab j:ℝ)/10000)*(1-(ptab j:ℝ)/10000):= by
    unfold qvar
    rw [Nat.cast_mul,Nat.cast_sub htab]
    ring
  rw [he]
  have h2:=p_half M k
  have hp:=mul_nonneg (sub_nonneg.mpr hh) (show 0≤ 1-p M k-(ptab j:ℝ)/10000 by linarith)
  nlinarith only [hp]
lemma edge_mono (M:ℝ) (hM:0<M): Monotone (edge M):= by
  intro a b hab
  unfold edge
  apply Nat.floor_mono
  gcongr
lemma delta_sum (N i:ℕ) (hN:N=8∨N=10) (hi:i<N):
    (∑ j∈range N,if i≤ j then delta N j else 0)=qvar i:= by
  rcases hN with rfl|rfl <;> interval_cases i <;> decide
def varWeight (M:ℝ) (N k:ℕ): ℕ:=
  ∑ j∈range N,if k≤ edge M j then delta N j else 0
set_option maxHeartbeats 250000 in
lemma weight_bound (M:ℝ) (hM:0<M) (N k:ℕ) (hN:N=8∨N=10):
    (varWeight M N k:ℝ)/100000000≤ p M k*(1-p M k):= by
  classical
  have hN10:N≤ 10:=by rcases hN with rfl|rfl<;>omega
  by_cases h:∃ j,j<N∧k≤ edge M j
  · let i:=Nat.find h
    have hi:=Nat.find_spec h
    have hiff(j:ℕ) (hj:j<N): k≤ edge M j ↔ i≤ j:= by
      constructor
      · intro hk; exact Nat.find_min' h ⟨hj,hk⟩
      · intro hij; exact hi.2.trans (edge_mono M hM hij)
    have he: varWeight M N k=qvar i:= by
      unfold varWeight
      rw [←delta_sum N i hN hi.1]
      apply sum_congr rfl
      intro j hj
      by_cases hh: k≤ edge M j
      · simp [hh,(hiff j (mem_range.mp hj)).mp hh]
      · have hn: ¬i≤ j:= fun h => hh ((hiff j (mem_range.mp hj)).mpr h)
        simp [hh,hn]
    rw [he]
    exact pvar_bin M k i hM (by omega) hi.2
  · have he: varWeight M N k=0:= by
      unfold varWeight
      apply sum_eq_zero
      intro j hj
      simp [show ¬k≤ edge M j from fun hh=>h ⟨j,mem_range.mp hj,hh⟩]
    rw [he]
    exact le_of_eq_of_le (by norm_num) (mul_nonneg (p_pos _ _).le (by linarith [p_half M k]))
end
end Z34
namespace Z34
open Real Finset Z2j Z35
noncomputable section
lemma prefix4 (n:ℕ): (∑ k∈Icc 1 n,(k:ℝ)^4)≥(n:ℝ)^5/5:= by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega:1≤ n+1)]
    push_cast
    nlinarith only [ih,show 0≤(n:ℝ)^4 by positivity,show 0≤(n:ℝ)^3 by positivity,show 0≤(n:ℝ)^2 by positivity,show 0≤(n:ℝ) by positivity]
lemma floor_power (x:ℝ) (hx:0≤ x): (⌊x⌋₊:ℝ)^5≥ x^5-5*x^4:= by
  let n:ℝ:=⌊x⌋₊
  have hn:0≤ n:=by dsimp[n]; positivity
  have hnx:n≤ x:=Nat.floor_le hx
  have hxn:x-n≤ 1:=by linarith [Nat.lt_floor_add_one x]
  have hpow (j:ℕ): n^j≤ x^j:=pow_le_pow_left₀ hn hnx j
  have hsum: x^4+x^3*n+x^2*n^2+x*n^3+n^4≤ 5*x^4:= by
    have h1:=mul_le_mul_of_nonneg_left hnx (show 0≤ x^3 by positivity)
    have h2:=mul_le_mul_of_nonneg_left (hpow 2) (show 0≤ x^2 by positivity)
    have h3:=mul_le_mul_of_nonneg_left (hpow 3) hx
    nlinarith only [h1,h2,h3,hpow 4]
  have h0:0≤ x^4+x^3*n+x^2*n^2+x*n^3+n^4:=by positivity
  have hh:=mul_le_mul hxn hsum h0 (by norm_num: (0:ℝ)≤ 1)
  have hEq:x^5-n^5=(x-n)*(x^4+x^3*n+x^2*n^2+x*n^3+n^4):=by ring
  nlinarith only [hh,hEq]
lemma prefix_edge (M:ℝ) (hM:225≤ M) (j:ℕ):
    M^5*((((j+1:ℕ):ℝ)/4)^5/5-(((j+1:ℕ):ℝ)/4)^4/225)≤
      ∑ k∈Icc 1 (edge M j),(k:ℝ)^4:= by
  let b:ℝ:=((j+1:ℕ):ℝ)/4
  have hM0:0<M:=by linarith
  have hb:0≤ b:=by dsimp[b]; positivity
  have hh:=floor_power (b*M) (by positivity)
  have h: (edge M j:ℝ)^5≥(b*M)^5-5*(b*M)^4:= by
    convert hh using 1
    · simp [edge,b,mul_div_assoc,div_mul_eq_mul_div]
  apply le_trans _ (prefix4 (edge M j))
  change M^5*(b^5/5-b^4/225)≤ _
  have hmul:=mul_le_mul_of_nonneg_right hM (show 0≤ M^4*b^4 by positivity)
  nlinarith only [h,hmul]
lemma weighted_prefix (M:ℝ) (N:ℕ) (hM:0<M) (hN:0<N):
    (∑ k∈Icc 1 (edge M (N-1)),(varWeight M N k:ℝ)*(k:ℝ)^4)=
      ∑ j∈range N,(delta N j:ℝ)*(∑ k∈Icc 1 (edge M j),(k:ℝ)^4):= by
  unfold varWeight
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  have hJ:j≤ N-1:= by have hh:=mem_range.mp hj; omega
  have he: (Icc 1 (edge M (N-1))).filter (fun k=>k≤ edge M j)=Icc 1 (edge M j):= by
    ext k
    simp
    have hh:=edge_mono M hM hJ
    omega
  simp_rw [ite_mul,zero_mul,←Finset.sum_filter]
  rw [he,←Finset.mul_sum]
lemma fold_sum_rat (f:ℕ→Rat) (N:ℕ): ((List.range N).map f).foldl (·+·) 0=∑ j∈range N,f j:= by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ,List.map_append,List.foldl_append,Finset.sum_range_succ]; simp [ih]
lemma base_cast (N:ℕ):
    (base N:ℝ)=∑ j∈range N,(delta N j:ℝ)/100000000*
        ((((j+1:ℕ):ℝ)/4)^5/5-(((j+1:ℕ):ℝ)/4)^4/225):= by
  unfold base
  rw [fold_sum_rat]
  push_cast
  apply sum_congr rfl
  intro j hj
  ring
end
end Z34
namespace Z34
open Real Finset Z2j Z35
noncomputable section
set_option maxHeartbeats 250000 in
lemma variance_lower (M:ℝ) (N:ℕ) (hM:225≤ M) (hN:N=8∨N=10):
    (if N=8 then (0.300:ℝ) else 0.346) * M^5 ≤
      ∑ k∈Icc 1 (edge M (N-1)),p M k*(1-p M k)*(k:ℝ)^4:= by
  have hM0:0<M:=by linarith
  have hN0:0<N:=by rcases hN with rfl|rfl <;> decide
  have hb: (if N=8 then (0.300:ℝ) else 0.346)≤(base N:ℝ):= by
    rcases hN with rfl|rfl
    · simp only [if_true]
      have hh: ((300/1000:Rat):ℝ)≤(base 8:ℝ):= Rat.cast_le.mpr base8.le
      push_cast at hh
      convert hh using 1 <;> norm_num
    · simp only [show ¬(10:ℕ)=8 by decide,if_false]
      have hh: ((346/1000:Rat):ℝ)≤(base 10:ℝ):= Rat.cast_le.mpr base10.le
      push_cast at hh
      convert hh using 1 <;> norm_num
  apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
  have h1: (base N:ℝ)*M^5 ≤
      (∑ j∈range N,(delta N j:ℝ)*(∑ k∈Icc 1 (edge M j),(k:ℝ)^4))/100000000:= by
    rw [base_cast,Finset.sum_mul,Finset.sum_div]
    apply sum_le_sum
    intro j hj
    rw [show (delta N j:ℝ)/100000000*
      ((((j+1:ℕ):ℝ)/4)^5/5-(((j+1:ℕ):ℝ)/4)^4/225)*M^5=
      (delta N j:ℝ)/100000000*(M^5*((((j+1:ℕ):ℝ)/4)^5/5-(((j+1:ℕ):ℝ)/4)^4/225)) by ring]
    have hh:= mul_le_mul_of_nonneg_left (prefix_edge M hM j) (show 0≤(delta N j:ℝ)/100000000 by positivity)
    convert hh using 1 <;> ring
  rw [←weighted_prefix M N hM0 hN0,Finset.sum_div] at h1
  apply h1.trans
  apply sum_le_sum
  intro k hk
  have hh:=mul_le_mul_of_nonneg_right (weight_bound M hM0 N k hN) (show 0≤(k:ℝ)^4 by positivity)
  convert hh using 1 <;> ring
end
end Z34
namespace Z29
open Real Complex Finset Z2j Z1s Z2x Z2a Z1t Z34
noncomputable section
lemma sine_bound (x B c:ℝ) (hx:0≤ x) (hB:x≤ B) (hc:0≤ c) (hC:c≤ 1-B^2/6):
    c*x≤ Real.sin x:= by
  have hb:0≤ B:=hx.trans hB
  have hh:=pow_le_pow_left₀ hx hB 2
  have hcoef: c≤ 1-x^2/6:= by linarith
  have hp:=mul_le_mul_of_nonneg_right hcoef hx
  linarith [Real.sin_ge_sub_cube hx,show c*x≤(1-x^2/6)*x from hp]
lemma prod_subset (M θ:ℝ) (N K:ℕ) (h:N≤ K):
    ‖∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)‖≤
    ‖∏ k∈Icc 1 N,centered (p M k) ((k:ℝ)^2*θ)‖:= by
  simp only [norm_prod]
  apply Finset.prod_le_prod_of_subset_of_le_one
  · intro k hk; exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans h⟩
  · intro k hk; exact norm_nonneg _
  · intro k hk hn; exact centered_norm _ _ (p_pos _ _).le ((p_half _ _).trans (by norm_num))
set_option maxHeartbeats 250000 in
lemma near_generic (M θ v c B U:ℝ) (K N:ℕ) (hM:0<M) (hθ:0≤ θ)
    (hN:N≤ K) (hU:∀ k∈Icc 1 N,(k:ℝ)^2*θ/2≤ B)
    (hc:0≤ c) (hcoef:c≤ 1-B^2/6) (hC:0≤ v)
    (hV:v*M^5≤∑ k∈Icc 1 N,p M k*(1-p M k)*(k:ℝ)^4)
    (hExp:U≤ c^2*v/2):
    ‖∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)‖≤ Real.exp (-U*(u M θ)^2):= by
  apply (prod_subset M θ N K hN).trans
  apply (prod_norm_upper (Icc 1 N) (p M) (fun k=>(k:ℝ)^2*θ)).trans
  apply Real.exp_le_exp.mpr
  have hP (k:ℕ) (hk:k∈Icc 1 N):
      c^2*θ^2*(p M k*(1-p M k)*(k:ℝ)^4)≤ y (p M k) ((k:ℝ)^2*θ):= by
    have hs:=sine_bound ((k:ℝ)^2*θ/2) B c (by positivity) (hU k hk) hc hcoef
    have hp:=pow_le_pow_left₀ (by positivity: 0≤ c*((k:ℝ)^2*θ/2)) hs 2
    have hvar:0≤ p M k*(1-p M k):= mul_nonneg (p_pos _ _).le (by linarith [p_half M k])
    have hh:=mul_le_mul_of_nonneg_left hp (show 0≤ 4*(p M k*(1-p M k)) by positivity)
    unfold y
    nlinarith only [hh]
  have hh:=sum_le_sum hP
  rw [←Finset.mul_sum] at hh
  have h2:=mul_le_mul_of_nonneg_left hV (show 0≤ c^2*θ^2 by positivity)
  have h3:=mul_le_mul_of_nonneg_right hExp (sq_nonneg (u M θ))
  rw [u_sq M θ hM] at h3
  rw [u_sq M θ hM]
  nlinarith only [hh,h2,h3]
set_option maxHeartbeats 250000 in
lemma near1 (M θ:ℝ) (K:ℕ) (hM:225≤ M) (hK:4*M≤(K:ℝ)) (hθ:0≤ θ)
    (hθ':θ*M^2≤ 1/4):
    ‖G M K θ‖≤ 1.25/M^2*Real.exp (-0.139*(u M θ)^2):= by
  have hM0:0<M:=by linarith
  have hN: edge M (10-1)≤ K:= by
    unfold edge
    apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    norm_num
    linarith
  have hV:=variance_lower M 10 hM (Or.inr rfl)
  simp at hV
  have hU (k:ℕ) (hk:k∈Icc 1 (edge M (10-1))): (k:ℝ)^2*θ/2≤ 25/32:= by
    have hk': (k:ℝ)≤(2.5:ℝ)*M:= by
      have h1:(k:ℝ)≤ edge M (10-1):=by exact_mod_cast (mem_Icc.mp hk).2
      apply h1.trans
      unfold edge
      have hh:=Nat.floor_le (show 0≤((10-1+1:ℕ):ℝ)*M/4 by positivity)
      convert hh using 1 <;> norm_num <;> ring
    have hs:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤ k) hk' 2
    have hmul:=mul_le_mul_of_nonneg_right hs hθ
    nlinarith only [hmul,hθ']
  have hp:=near_generic M θ 0.346 0.898 (25/32) 0.139 K (edge M (10-1)) hM0 hθ hN hU (by norm_num) (by norm_num) (by norm_num) hV (by norm_num)
  have hf:=factor_norm M θ hM0
  rw [abs_of_nonneg hθ] at hf
  have hfac: ‖factor M θ‖≤ 1.25/M^2:= by
    apply hf.trans
    apply (le_div_iff₀ (by positivity: 0<M^2)).mpr
    have hEq: (1/M^2+θ)*M^2=1+θ*M^2:= by field_simp
    rw [hEq]; linarith
  change ‖factor M θ * ∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)‖≤ _
  rw [norm_mul]
  exact mul_le_mul hfac hp (norm_nonneg _) (by positivity)
set_option maxHeartbeats 250000 in
lemma near2 (M θ:ℝ) (K:ℕ) (hM:225≤ M) (hK:4*M≤(K:ℝ)) (hθ:0≤ θ)
    (hθ':θ*M^2≤ 1/2):
    ‖G M K θ‖≤ 1.5/M^2*Real.exp (-0.104*(u M θ)^2):= by
  have hM0:0<M:=by linarith
  have hN: edge M (8-1)≤ K:= by
    unfold edge
    apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast; norm_num; linarith
  have hV:=variance_lower M 8 hM (Or.inl rfl)
  simp at hV
  have hU (k:ℕ) (hk:k∈Icc 1 (edge M (8-1))): (k:ℝ)^2*θ/2≤ 1:= by
    have hk': (k:ℝ)≤(2:ℝ)*M:= by
      have h1:(k:ℝ)≤ edge M (8-1):=by exact_mod_cast (mem_Icc.mp hk).2
      apply h1.trans
      unfold edge
      have hh:=Nat.floor_le (show 0≤((8-1+1:ℕ):ℝ)*M/4 by positivity)
      convert hh using 1 <;> norm_num <;> ring
    have hs:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤ k) hk' 2
    have hmul:=mul_le_mul_of_nonneg_right hs hθ
    nlinarith only [hmul,hθ']
  have hp:=near_generic M θ 0.300 (5/6) 1 0.104 K (edge M (8-1)) hM0 hθ hN hU (by norm_num) (by norm_num) (by norm_num) hV (by norm_num)
  have hf:=factor_norm M θ hM0
  rw [abs_of_nonneg hθ] at hf
  have hfac: ‖factor M θ‖≤ 1.5/M^2:= by
    apply hf.trans
    apply (le_div_iff₀ (by positivity: 0<M^2)).mpr
    have hEq: (1/M^2+θ)*M^2=1+θ*M^2:= by field_simp
    rw [hEq]; linarith
  change ‖factor M θ * ∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)‖≤ _
  rw [norm_mul]
  exact mul_le_mul hfac hp (norm_nonneg _) (by positivity)
end
end Z29
namespace Z13
open Finset ZMod Complex
noncomputable section
variable (q:ℕ) [NeZero q]
def coeff (a b:ZMod q): ℂ:= ∑ j:ZMod q,stdAddChar (a*j^2-b*j)
lemma coeff_dft (a b:ZMod q):
    coeff q a b = ZMod.dft (fun j:ZMod q=>stdAddChar (a*j^2)) b:= by
  rw [ZMod.dft_apply]
  unfold coeff
  apply sum_congr rfl
  intro j hj
  rw [smul_eq_mul,←AddChar.map_add_eq_mul]
  congr 1
  ring
lemma inversion (a t:ZMod q):
    stdAddChar (a*t^2) = (q:ℂ)⁻¹ * ∑ b:ZMod q,stdAddChar (b*t)*coeff q a b:= by
  simp_rw [coeff_dft]
  have ht:= congrFun ((ZMod.dft (N:=q) (E:=ℂ)).symm_apply_apply (fun j:ZMod q=>stdAddChar (a*j^2))) t
  rw [ZMod.invDFT_apply] at ht
  simpa only [smul_eq_mul] using ht.symm
end
end Z13
namespace Z16
open Real Set MeasureTheory
noncomputable section
def f (c:ℝ) (x:ℝ):ℝ:= Real.exp (-c*x^2)
lemma f_nonneg (c x:ℝ): 0≤ f c x:= by unfold f; positivity
lemma f_antitone (c:ℝ) (hc:0<c): AntitoneOn (f c) (Ici 0):= by
  intro x hx y hy hxy
  unfold f
  apply Real.exp_le_exp.mpr
  have hp:=pow_le_pow_left₀ hx hxy 2
  nlinarith only [mul_le_mul_of_nonneg_left hp hc.le]
lemma f_integrable (c:ℝ) (hc:0<c): Integrable (f c):= by
  exact integrable_exp_neg_mul_sq hc
lemma f_summable_nat (c:ℝ) (hc:0<c): Summable (fun n:ℕ=>f c n):=
    (f_antitone c hc).summable_of_integrableOn_Ioi_zero (f_integrable c hc).integrableOn (fun x _=>f_nonneg c x)
lemma f_summable_int (c:ℝ) (hc:0<c): Summable (fun n:ℤ=>f c n):= by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_,?_⟩
  · simpa using f_summable_nat c hc
  · simpa [f] using f_summable_nat c hc
lemma f_even (c:ℝ): Function.Even (fun n:ℤ=>f c n):= by intro n; simp [f]
lemma integral_bound (c:ℝ) (hc:0<c):
    (∑' n:ℕ,f c (n+1:ℕ))≤ Real.sqrt (Real.pi/c)/2:= by
  have h:=(f_antitone c hc).tsum_add_one_le_integral (f_integrable c hc).integrableOn (fun x _=>f_nonneg c x)
  simp only [f,←neg_mul] at h
  rw [integral_gaussian_Ioi] at h
  exact h
lemma int_sum_eq (c:ℝ) (hc:0<c):
    (∑' n:ℤ,f c n) = 1+2*(∑' n:ℕ,f c (n+1:ℕ)):= by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (f_even c) (f_summable_int c hc)]
  simp only [Int.cast_zero,Int.cast_natCast]
  rw [tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>f c n)]
  simp [f,two_nsmul,two_mul]
lemma int_sum_bound (c:ℝ) (hc:0<c):
    (∑' n:ℤ,f c n)≤1+Real.sqrt (Real.pi/c):= by
  rw [int_sum_eq c hc]
  linarith [integral_bound c hc]
lemma shifted_complex_summable (z:ℂ) (hz:0<z.re) (b:ℝ):
    Summable (fun n:ℤ=>Complex.exp (-z*(n:ℂ)^2+(2*Real.pi*Complex.I*b)*n)):= by
  apply Summable.of_norm_bounded (f_summable_int z.re hz)
  intro n
  rw [Complex.norm_exp]
  unfold f
  apply le_of_eq
  congr 1
  simp [Complex.mul_re,Complex.add_re,pow_two]
end
end Z16
namespace Z2g
open ZMod Finset
noncomputable section
variable (q:ℕ) [NeZero q]
def idx (p:ZMod q × ℤ): ℤ:= (q:ℤ)*p.2+p.1.val
lemma idx_cast (p:ZMod q × ℤ): (idx q p:ZMod q)=p.1:= by
  unfold idx
  push_cast
  simp
lemma idx_injective: Function.Injective (idx q):= by
  intro p r h
  have h1: p.1=r.1:= by
    rw [←idx_cast q p,←idx_cast q r,h]
  have hq:(q:ℤ)≠0:=by exact_mod_cast NeZero.ne q
  have h2:p.2=r.2:= by
    unfold idx at h
    rw [h1] at h
    exact mul_left_cancel₀ hq (by omega)
  exact Prod.ext h1 h2
lemma idx_surjective: Function.Surjective (idx q):= by
  intro n
  obtain ⟨k,hk⟩:∃ k:ℤ,n=((n:ZMod q).val:ℤ)+q*k:=
    (ZMod.intCast_eq_iff q n (n:ZMod q)).mp rfl
  refine ⟨((n:ZMod q),k),?_⟩
  change (q:ℤ)*k+(n:ZMod q).val=n
  rw [add_comm]
  exact hk.symm
def equiv: ZMod q × ℤ ≃ ℤ:= Equiv.ofBijective (idx q) ⟨idx_injective q,idx_surjective q⟩
lemma split_sum (f:ℤ→ℂ) (hf:Summable f):
    (∑' n:ℤ,f n)=∑ b:ZMod q,∑' j:ℤ,f ((q:ℤ)*j+b.val):= by
  have h: Summable (fun p:ZMod q×ℤ=>f (idx q p)):= hf.comp_injective (idx_injective q)
  rw [←(equiv q).tsum_eq f]
  change (∑' p:ZMod q×ℤ,f (idx q p))=_
  rw [h.tsum_prod' (fun b=>hf.comp_injective (fun i j hij=>by
    have hi:idx q (b,i)=idx q (b,j):=hij
    exact congrArg Prod.snd (idx_injective q hi)))]
  simp [idx,tsum_fintype]
end
end Z2g
namespace Z33
open Complex ZMod Finset Z13 Z16 Z2g
noncomputable section
variable (q:ℕ) [NeZero q]
def tw (a:ZMod q) (z:ℂ) (n:ℤ):ℂ:=
  Complex.exp (-Real.pi*z*(n:ℂ)^2)*stdAddChar (a*(n:ZMod q)^2)
def dual (z:ℂ) (n:ℤ):ℂ:=
  Complex.exp (-Real.pi/z*((n:ℂ)/q)^2)
def pref (z:ℂ):ℂ:= 1/z^(1/2:ℂ)
lemma char_exp (b:ZMod q) (n:ℤ):
    stdAddChar (b*(n:ZMod q))=Complex.exp (2*Real.pi*Complex.I*(b.val:ℂ)*n/q):= by
  conv_lhs => rw [←ZMod.natCast_zmod_val b]
  have h: (b.val:ZMod q)*(n:ZMod q)=((b.val:ℤ)*n:ℤ):= by push_cast; rfl
  rw [h,ZMod.stdAddChar_coe]
  push_cast
  congr 1 <;> ring
lemma pref_poisson (z:ℂ) (hz:0<z.re) (b:ZMod q):
    (∑' n:ℤ,Complex.exp (-Real.pi*z*(n:ℂ)^2)*stdAddChar (b*(n:ZMod q))) =
    pref z * ∑' n:ℤ,dual q z ((q:ℤ)*n-b.val):= by
  simp_rw [char_exp,←Complex.exp_add]
  have hp:= Complex.tsum_exp_neg_quadratic hz (Complex.I*(b.val:ℂ)/q)
  unfold pref dual
  have hq:(q:ℂ)≠0:=by exact_mod_cast NeZero.ne q
  have hL (n:ℤ): -Real.pi*z*(n:ℂ)^2+2*Real.pi*Complex.I*(b.val:ℂ)*n/q=
      -Real.pi*z*(n:ℂ)^2+2*Real.pi*(Complex.I*(b.val:ℂ)/q)*n:= by ring
  simp_rw [hL]
  rw [hp]
  congr 1
  apply tsum_congr
  intro n
  congr 1
  have hI: Complex.I*(Complex.I*(b.val:ℂ)/q)=-(b.val:ℂ)/q:= by
    rw [mul_div_assoc,←mul_assoc,Complex.I_mul_I]; ring
  rw [hI]
  push_cast
  field_simp [hq]
  ring
lemma quad_summable (z:ℂ) (hz:0<z.re) (b:ZMod q):
    Summable (fun n:ℤ=>Complex.exp (-Real.pi*z*(n:ℂ)^2)*stdAddChar (b*(n:ZMod q))):= by
  have hpi:0<(Real.pi*z).re:= by rw [Complex.re_ofReal_mul]; positivity
  have h:=shifted_complex_summable (Real.pi*z) hpi ((b.val:ℝ)/q)
  simpa only [char_exp,←Complex.exp_add,show ∀ n:ℤ,-(Real.pi:ℂ)*z*(n:ℂ)^2=-(Real.pi*z)*(n:ℂ)^2 from fun n=>by ring,Complex.ofReal_div,Complex.ofReal_natCast,show ∀ n:ℤ,2*Real.pi*Complex.I*(b.val:ℂ)*n/q=(2*Real.pi*Complex.I*((b.val:ℂ)/q))*n from fun n=>by ring] using h
lemma twisted_split (a:ZMod q) (z:ℂ) (hz:0<z.re):
    (∑' n:ℤ,tw q a z n)=((q:ℂ)⁻¹*pref z)*
      ∑ b:ZMod q,coeff q a b * (∑' n:ℤ,dual q z ((q:ℤ)*n-b.val)):= by
  unfold tw
  simp_rw [inversion q a]
  have hEq (n:ℤ): Complex.exp (-Real.pi*z*(n:ℂ)^2) *
      ((q:ℂ)⁻¹*∑ b:ZMod q,stdAddChar (b*(n:ZMod q))*coeff q a b)=
      ∑ b:ZMod q,((q:ℂ)⁻¹*coeff q a b)*
        (Complex.exp (-Real.pi*z*(n:ℂ)^2)*stdAddChar (b*(n:ZMod q))):= by
    rw [←mul_assoc,Finset.mul_sum]
    apply sum_congr rfl
    intro b hb
    ring
  simp_rw [hEq]
  rw [Summable.tsum_finsetSum]
  · simp_rw [tsum_mul_left,pref_poisson q z hz]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b hb
    ring
  · intro b hb
    exact (quad_summable q z hz b).mul_left _
end
end Z33
namespace Z12
open Finset ZMod Complex Z13
noncomputable section
variable (q:ℕ) [NeZero q]
lemma char_norm (z:ZMod q): ‖stdAddChar z‖=1:= by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
lemma char_conj (z:ZMod q): star (stdAddChar z)=stdAddChar (-z):= by
  have h: stdAddChar z * stdAddChar (-z) = 1:= by rw [←AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  have h': stdAddChar z * star (stdAddChar z) = 1:= by
    change stdAddChar z * (starRingEnd ℂ) (stdAddChar z)=1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,char_norm]; norm_num
  have hz0: (stdAddChar z:ℂ)≠0:= by intro hz; have hn:=char_norm q z; rw [hz,norm_zero] at hn; norm_num at hn
  apply mul_left_cancel₀ hz0
  rw [h,h']
lemma char_sum (t: ZMod q): (∑ i:ZMod q,stdAddChar (t*i))=if t=0 then (q:ℂ) else 0:= by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
lemma normSq_double (a b:ZMod q):
    (‖coeff q a b‖:ℂ)^2 =
      ∑ h:ZMod q,stdAddChar (a*h^2-b*h) *
        (if 2*a*h=0 then (q:ℂ) else 0):= by
  rw [←Complex.ofReal_pow,←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  unfold coeff
  rw [map_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  change (∑ j:ZMod q,∑ k:ZMod q,stdAddChar (a*j^2-b*j) * star (stdAddChar (a*k^2-b*k)))=_
  simp_rw [char_conj,←AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  have hd (k:ZMod q):
      (∑ j:ZMod q,stdAddChar (a*j^2-b*j + -(a*k^2-b*k))) =
      ∑ h:ZMod q,stdAddChar (a*h^2-b*h)*stdAddChar ((2*a*h)*k):= by
    rw [←(Equiv.addLeft k).sum_comp] <;> try solve | simp
    apply sum_congr rfl
    intro h hh
    rw [←AddChar.map_add_eq_mul]
    change stdAddChar (a*(k+h)^2-b*(k+h)+ -(a*k^2-b*k))=stdAddChar (a*h^2-b*h+2*a*h*k)
    congr 1
    ring
  simp_rw [hd]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,char_sum]
lemma two_cancel (a h:ZMod q) (ha:IsUnit a): 2*a*h=0 ↔ 2*h=0:= by
  rw [show 2*a*h=a*(2*h) by ring]
  exact ⟨fun h0=>ha.mul_left_cancel (by simpa using h0),fun h0=>by simp[h0]⟩
lemma two_zero_iff (h:ZMod q): 2*h=0 ↔ -h=h:= by
  rw [two_mul,add_eq_zero_iff_neg_eq]
lemma card_two (q:ℕ) [NeZero q]:
    (Finset.univ.filter (fun h:ZMod q=>2*h=0)).card≤2:= by
  classical
  let t:ZMod q:= (q/2:ℕ)
  refine (Finset.card_le_card (t:={0,t}) ?_).trans ?_
  · intro h hh
    have h2:= (two_zero_iff q h).mp (mem_filter.mp hh).2
    rcases (ZMod.neg_eq_self_iff h).mp h2 with hz|hv
    · simp[hz]
    · have hval:h.val=q/2:=by omega
      have hh':h=t:= by
        rw [←ZMod.natCast_zmod_val h]
        simp[hval,t]
      simp[hh']
  · simpa using Finset.card_insert_le (0:ZMod q) {t}
lemma card_two_odd (hq:Odd q):
    (Finset.univ.filter (fun h:ZMod q=>2*h=0)).card≤1:= by
  classical
  refine (Finset.card_le_card (t:={0}) ?_).trans (by simp)
  intro h hh
  have h2:= (two_zero_iff q h).mp (mem_filter.mp hh).2
  rcases (ZMod.neg_eq_self_iff h).mp h2 with hz|hv
  · simp[hz]
  · obtain ⟨d,hd⟩:=hq
    omega
lemma normSq_bound (a b:ZMod q) (ha:IsUnit a):
    ‖coeff q a b‖^2 ≤ 2*(q:ℝ):= by
  have he:= congrArg norm (normSq_double q a b)
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at he
  rw [he]
  apply (norm_sum_le _ _).trans
  simp_rw [two_cancel q a _ ha]
  simp only [norm_mul,char_norm,one_mul,apply_ite,Complex.norm_natCast,norm_zero]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_two q) (by positivity)
lemma normSq_bound_odd (a b:ZMod q) (ha:IsUnit a) (hq:Odd q):
    ‖coeff q a b‖^2 ≤ (q:ℝ):= by
  have he:= congrArg norm (normSq_double q a b)
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at he
  rw [he]
  apply (norm_sum_le _ _).trans
  simp_rw [two_cancel q a _ ha]
  simp only [norm_mul,char_norm,one_mul,apply_ite,Complex.norm_natCast,norm_zero]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  simpa using mul_le_mul_of_nonneg_right (show ((Finset.univ.filter (fun h:ZMod q=>2*h=0)).card:ℝ)≤1 by exact_mod_cast card_two_odd q hq) (show 0≤(q:ℝ) by positivity)
end
end Z12
namespace Z1q
open Real Complex
noncomputable section
def w (s:ℝ):ℝ:= Real.sqrt (1+s^2)
def z (s:ℝ):ℂ:= 1-Complex.I*(s:ℂ)
def P (s:ℝ):ℂ:= 1/(z s)^(1/2:ℂ)
lemma w_pos (s:ℝ): 0<w s:= by unfold w; positivity
lemma w_sq (s:ℝ): w s^2=1+s^2:= Real.sq_sqrt (by positivity)
lemma w_ge (s:ℝ): 1≤ w s:= by
  have h:=w_sq s
  nlinarith [w_pos s,sq_nonneg s]
lemma z_norm (s:ℝ): ‖z s‖=w s:= by
  have he: ‖z s‖^2=1+s^2:= by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [z,Complex.mul_re,Complex.mul_im,pow_two]
  rw [←w_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (w_pos s).le).mp he
lemma z_ne (s:ℝ): z s≠0:= norm_pos_iff.mp (by rw [z_norm]; exact w_pos s)
lemma P_sq (s:ℝ): P s^2=(z s)⁻¹:= by
  unfold P
  rw [div_pow,←Complex.cpow_nat_mul]
  norm_num [Complex.cpow_one,one_div]
lemma P_normSq (s:ℝ): ‖P s‖^2=1/w s:= by
  rw [←norm_pow,P_sq,norm_inv,z_norm,one_div]
lemma P_sq_re (s:ℝ): (P s^2).re=1/(w s)^2:= by
  rw [P_sq,Complex.inv_re,Complex.normSq_eq_norm_sq,z_norm]
  simp [z,Complex.mul_re]
set_option maxHeartbeats 250000 in
lemma q4_real (s:ℝ): ((1+Complex.I)/2*P s).re≤0.6 ∧ ((1-Complex.I)/2*P s).re≤0.6:= by
  let u:ℝ:= (P s).re
  let v:ℝ:= (P s).im
  let a:ℝ:= 1/w s
  have hae: u^2+v^2=a:= by
    have h:=P_normSq s
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h
    simpa [u,v,a,pow_two] using h
  have hdiff: u^2-v^2=a^2:= by
    have h:=P_sq_re s
    rw [pow_two,Complex.mul_re] at h
    dsimp [u,v,a]
    rw [div_pow,one_pow]
    simpa [pow_two] using h
  have ha0:0≤ a:=by dsimp[a]; exact one_div_nonneg.mpr (w_pos s).le
  have ha1:a≤1:=by
    dsimp[a]
    exact (div_le_iff₀ (w_pos s)).mpr (by simpa using w_ge s)
  have hp: (2*u*v)^2=a^2-a^4:= by
    have h1:=congrArg (fun x:ℝ=>x^2) hae
    have h2:=congrArg (fun x:ℝ=>x^2) hdiff
    nlinarith only [h1,h2]
  have hsmall: |2*u*v|≤0.5:= by
    have h:=sq_nonneg (a^2-0.5)
    have hb: (|2*u*v|)^2≤0.5^2:= by rw [sq_abs,hp]; nlinarith only [h]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp hb
  have hbound: a+|2*u*v|≤1.44:= by
    by_cases h:a≤0.9
    · linarith
    · have ha2:a^2≤1:= by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
      have ha2': 0.81≤ a^2:= by nlinarith [mul_nonneg (show 0≤ a-0.9 by linarith) (show 0≤ a+0.9 by positivity)]
      have hh:=mul_le_mul_of_nonneg_left (show 1-a^2≤0.19 by linarith) (sq_nonneg a)
      have hb: (|2*u*v|)^2≤0.44^2:= by
        rw [sq_abs,hp]
        nlinarith only [hh,ha2]
      have hab:= (sq_le_sq₀ (abs_nonneg _) (by norm_num: (0:ℝ)≤0.44)).mp hb
      linarith
  have hplus:(u+v)^2≤1.44:= by nlinarith only [hae,hbound,le_abs_self (2*u*v)]
  have hminus:(u-v)^2≤1.44:= by nlinarith only [hae,hbound,neg_le_abs (2*u*v)]
  have hp1: u+v≤1.2:= by nlinarith
  have hm1: u-v≤1.2:= by nlinarith
  constructor
  · have h:((1+Complex.I)/2*P s).re=(u-v)/2:= by
      simp [u,v,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
      ring
    rw [h]; linarith
  · have h:((1-Complex.I)/2*P s).re=(u+v)/2:= by
      simp [u,v,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
      ring
    rw [h]; linarith
end
end Z1q
namespace Zq
open Real Complex Finset ZMod Z33 Z12 Z13 Z16 Z2g Z1q
noncomputable section
variable (q:ℕ) [NeZero q]
def scale (M:ℝ):ℝ:= Real.sqrt Real.pi*M
def A (M s:ℝ):ℂ:= ((1/(Real.pi*M^2):ℝ):ℂ)*z s
def lam (M s:ℝ):ℝ:= Real.pi^2*M^2/((q:ℝ)^2*(w s)^2)
lemma A_re (M s:ℝ) (hM:0<M): 0<(A M s).re:= by
  unfold A
  rw [Complex.re_ofReal_mul]
  have hz: (z s).re=1:= by simp [z,Complex.mul_re]
  rw [hz,mul_one]
  positivity
lemma norm_factor (M s:ℝ) (hM:0<M): pref (A M s) = (scale M:ℂ)*P s:= by
  unfold A pref P
  let c:ℝ:=1/(Real.pi*M^2)
  have hc:0<c:=by dsimp[c]; positivity
  have hC:(c:ℂ)≠0:=by exact_mod_cast hc.ne'
  have hz:=z_ne s
  have hp: ((c:ℂ)*z s)^(1/2:ℂ)=(c:ℂ)^(1/2:ℂ)*(z s)^(1/2:ℂ):= by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hC hz),Complex.log_ofReal_mul hc hz,
      add_mul,Complex.exp_add,Complex.ofReal_log hc.le,←Complex.cpow_def_of_ne_zero hC,←Complex.cpow_def_of_ne_zero hz]
  change 1/((c:ℂ)*z s)^(1/2:ℂ)=_
  rw [hp]
  have hc1: 1/(c:ℂ)^(1/2:ℂ)=(scale M:ℂ):= by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,←Complex.ofReal_cpow hc.le]
    change ((1:ℝ):ℂ)/((c^(1/2:ℝ):ℝ):ℂ)=_
    rw [←Complex.ofReal_div,←Real.sqrt_eq_rpow]
    congr 1
    dsimp[c,scale]
    rw [Real.sqrt_div (by norm_num),Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq hM.le,Real.sqrt_one,one_div_div,div_one]
  rw [←hc1]
  simp only [one_div,mul_inv_rev]
  ring
lemma A_inv_re (M s:ℝ) (hM:0<M):
    (A M s)⁻¹.re=Real.pi*M^2/(w s)^2:= by
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
  have hRe: (A M s).re = 1/(Real.pi*M^2):= by
    unfold A
    rw [Complex.re_ofReal_mul]
    simp [z,Complex.mul_re]
  rw [hRe]
  unfold A
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),z_norm]
  field_simp [show M≠0 from hM.ne',show Real.pi≠0 from Real.pi_pos.ne',(w_pos s).ne'] <;> ring
lemma dual_norm (M s:ℝ) (hM:0<M) (n:ℤ):
    ‖dual q (A M s) n‖=f (lam q M s) n:= by
  unfold dual f lam
  rw [Complex.norm_exp]
  congr 1
  have he:(-Real.pi:ℂ)/A M s = (-Real.pi:ℂ)*(A M s)⁻¹:= by rw [div_eq_mul_inv]
  rw [he]
  have hn: ((n:ℂ)/q)^2=((((n:ℝ)/q)^2:ℝ):ℂ):= by push_cast; rfl
  rw [hn,Complex.re_mul_ofReal,←Complex.ofReal_neg,Complex.re_ofReal_mul,A_inv_re M s hM]
  push_cast
  field_simp [show (q:ℝ)≠0 by exact_mod_cast NeZero.ne q,(w_pos s).ne']
  <;> ring
lemma lam_pos (M s:ℝ) (hM:0<M): 0<lam q M s:= by
  unfold lam
  exact div_pos (by positivity) (mul_pos (sq_pos_of_ne_zero (by exact_mod_cast NeZero.ne q)) (sq_pos_of_pos (w_pos s)))
lemma coeff_dual_summable (a:ZMod q) (M s:ℝ) (hM:0<M) (ha:IsUnit a):
    Summable (fun n:ℤ=>coeff q a ((-n:ℤ):ZMod q)*dual q (A M s) n):= by
  apply Summable.of_norm_bounded ((f_summable_int (lam q M s) (lam_pos q M s hM)).mul_left (Real.sqrt (2*q)))
  intro n
  rw [norm_mul,dual_norm q M s hM]
  apply mul_le_mul_of_nonneg_right _ (f_nonneg _ _)
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  exact normSq_bound q a _ ha
set_option maxHeartbeats 250000 in
lemma remainder_bound (a:ZMod q) (M s:ℝ) (hM:0<M) (ha:IsUnit a) (C:ℝ)
    (hC:0≤ C) (hcoeff:∀ b:ZMod q,‖coeff q a b‖≤ C):
    ‖(∑' n:ℤ,coeff q a ((-n:ℤ):ZMod q)*dual q (A M s) n)-coeff q a 0‖ ≤
      C*(2*(∑' n:ℕ,f (lam q M s) (n+1:ℕ))):= by
  have hs:=coeff_dual_summable q a M s hM ha
  have ht:= tsum_int_eq_zero_add_tsum_pnat hs
  rw [ht]
  have h0: coeff q a ((-(0:ℤ):ℤ):ZMod q)*dual q (A M s) 0=coeff q a 0:= by simp [dual]
  rw [h0,add_assoc,add_sub_cancel_left]
  have hsum (sgn:ℤ) (hf:sgn=1 ∨ sgn= -1):
      ‖∑' n:ℕ+,coeff q a ((-(sgn*n):ℤ):ZMod q)*dual q (A M s) (sgn*n)‖≤
      C*(∑' n:ℕ,f (lam q M s) (n+1:ℕ)):= by
    have hinj: Function.Injective (fun n:ℕ+=>sgn*(n:ℤ)):= by
      intro x y h
      rcases hf with rfl|rfl <;> simp at h <;> exact_mod_cast h
    have hh:=hs.comp_injective hinj
    apply (norm_tsum_le_tsum_norm hh.norm).trans
    have hc: Summable (fun n:ℕ+=>C*f (lam q M s) (n:ℕ)):= by
      exact ((f_summable_nat (lam q M s) (lam_pos q M s hM)).mul_left C).comp_injective PNat.coe_injective
    have hle:= Summable.tsum_le_tsum (fun n:ℕ+=>by
      dsimp only [Function.comp_apply]
      rw [norm_mul,dual_norm q M s hM]
      have he:f (lam q M s) (((sgn*(n:ℤ)):ℤ):ℝ)=f (lam q M s) (n:ℕ):= by
        rcases hf with rfl|rfl <;> simp [f]
      rw [he]
      exact mul_le_mul_of_nonneg_right (hcoeff _) (f_nonneg _ _)) hh.norm hc
    rw [tsum_mul_left,tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>f (lam q M s) n)] at hle
    exact hle
  apply (norm_add_le _ _).trans
  have h1:=hsum 1 (Or.inl rfl)
  have h2:=hsum (-1) (Or.inr rfl)
  simp only [one_mul,neg_one_mul] at h1 h2
  linarith only [h1,h2]
end
end Zq
namespace Zt
open Real
noncomputable section
def mu (q:ℕ):ℝ:= Real.sqrt ((if Odd q then 1 else 2:ℝ)/(q:ℝ))
lemma mu_nonneg (q:ℕ): 0≤ mu q:= Real.sqrt_nonneg _
lemma mu_sq (q:ℕ) (hq:0<q): (mu q)^2=(if Odd q then 1 else 2:ℝ)/(q:ℝ):= by
  unfold mu
  apply Real.sq_sqrt
  apply div_nonneg
  · split <;> norm_num
  · positivity
lemma mu_sq_le (q:ℕ) (hq:0<q): (mu q)^2≤2/(q:ℝ):= by
  rw [mu_sq q hq]; apply div_le_div_of_nonneg_right _ (by positivity); split <;> norm_num
lemma mu_le_one (q:ℕ) (hq:0<q): mu q≤1:= by
  apply (sq_le_sq₀ (mu_nonneg q) (by norm_num:(0:ℝ)≤1)).mp
  rw [mu_sq q hq]
  by_cases h:q=1
  · simp[h]
  · have hq2:(2:ℝ)≤ q:=by exact_mod_cast (show 2≤ q by omega)
    split <;> apply (div_le_iff₀ (by positivity:(0:ℝ)<q)).mpr <;> norm_num <;> omega
lemma w_le (s:ℝ): Real.sqrt (1+s^2)≤1+|s|:= by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith only [sq_abs s,abs_nonneg s]
lemma remainder_general (M w:ℝ) (q:ℕ) (hM:225≤ M) (hq:0<q) (hw:1≤ w)
    (hqw:(q:ℝ)*w≤7.32*M):
    mu q*(q:ℝ)*Real.sqrt w/(Real.sqrt Real.pi*M)≤0.145:= by
  have hM0:0<M:=by linarith
  have hqR:0<(q:ℝ):=by exact_mod_cast hq
  have hpi:3.14≤ Real.pi:=by linarith [Real.pi_gt_d4]
  have h0: (0:ℝ)≤ mu q*(q:ℝ)*Real.sqrt w/(Real.sqrt Real.pi*M):= by
    exact div_nonneg (mul_nonneg (mul_nonneg (mu_nonneg q) hqR.le) (Real.sqrt_nonneg _)) (by positivity)
  apply (sq_le_sq₀ h0 (by norm_num:(0:ℝ)≤0.145)).mp
  rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt Real.pi_pos.le]
  apply (div_le_iff₀ (by positivity)).mpr
  have hh:=mul_le_mul_of_nonneg_right (mu_sq_le q hq) (show 0≤(q:ℝ)^2*w by positivity)
  have hEq: 2/(q:ℝ)*((q:ℝ)^2*w)=2*(q:ℝ)*w:= by field_simp [hqR.ne'] <;> ring
  rw [hEq] at hh
  have hqbound:= mul_le_mul_of_nonneg_left hqw (by norm_num: (0:ℝ)≤2)
  have hpm:= mul_le_mul_of_nonneg_right hpi (sq_nonneg M)
  have hM2:= mul_le_mul_of_nonneg_right hM (show 0≤ M by positivity)
  nlinarith only [hh,hqbound,hpm,hM2]
lemma bulk_lead (q:ℕ) (w:ℝ) (hq:0<q) (hw:1≤ w)
    (h:32≤ q ∨ 16≤ w ∨ (5≤ q ∧ q≠6 ∧ 4≤ w)):
    mu q/Real.sqrt w≤0.25:= by
  have hw0:0<w:=by linarith
  have hqR:0<(q:ℝ):=by exact_mod_cast hq
  apply (sq_le_sq₀ (div_nonneg (mu_nonneg q) (Real.sqrt_nonneg _)) (by norm_num:(0:ℝ)≤0.25)).mp
  rw [div_pow,Real.sq_sqrt hw0.le]
  apply (div_le_iff₀ hw0).mpr
  rcases h with hq32|hw16|⟨hq5,hq6,hw4⟩
  · have hqR':(32:ℝ)≤ q:=by exact_mod_cast hq32
    have hm:2/(q:ℝ)≤1/16:= (div_le_iff₀ hqR).mpr (by linarith)
    linarith only [mu_sq_le q hq,hm,hw]
  · have hm:=pow_le_pow_left₀ (mu_nonneg q) (mu_le_one q hq) 2
    have hm': (mu q)^2≤(1:ℝ):= by exact hm.trans (by norm_num)
    linarith only [hm',hw16]
  · by_cases ho:Odd q
    · rw [mu_sq q hq,if_pos ho]
      have hq5R:(5:ℝ)≤ q:=by exact_mod_cast hq5
      have hm:1/(q:ℝ)≤1/4:=(div_le_iff₀ hqR).mpr (by linarith)
      linarith only [hm,hw4]
    · have hq8: 8≤ q:=by
        have he:Even q:=Nat.not_odd_iff_even.mp ho
        obtain ⟨n,hn⟩:=he
        omega
      have hq8R:(8:ℝ)≤ q:=by exact_mod_cast hq8
      have hm:2/(q:ℝ)≤1/4:=(div_le_iff₀ hqR).mpr (by linarith)
      linarith only [mu_sq_le q hq,hm,hw4]
lemma lambda_large_small (M w:ℝ) (q:ℕ) (hM:225≤ M) (hq:0<q) (hw:0<w)
    (h: (q≤31∧w≤4) ∨ (q≤6∧w≤16)):
    30≤ Real.pi^2*M^2/((q:ℝ)^2*w^2):= by
  have hqR:0<(q:ℝ):=by exact_mod_cast hq
  have hp:=pow_le_pow_left₀ (by norm_num: (0:ℝ)≤3.14) (show 3.14≤ Real.pi by linarith [Real.pi_gt_d4]) 2
  have hM2:=pow_le_pow_left₀ (by norm_num: (0:ℝ)≤225) hM 2
  apply (le_div_iff₀ (by positivity)).mpr
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hq':(q:ℝ)≤31:=by exact_mod_cast h1
    have hq2:=pow_le_pow_left₀ hqR.le hq' 2
    have hw2:=pow_le_pow_left₀ hw.le h2 2
    have hprod:=mul_le_mul hq2 hw2 (sq_nonneg w) (by norm_num:(0:ℝ)≤31^2)
    have hbig:=mul_le_mul hp hM2 (by positivity:(0:ℝ)≤225^2) (sq_nonneg Real.pi)
    nlinarith only [hprod,hbig]
  · have hq':(q:ℝ)≤6:=by exact_mod_cast h1
    have hq2:=pow_le_pow_left₀ hqR.le hq' 2
    have hw2:=pow_le_pow_left₀ hw.le h2 2
    have hprod:=mul_le_mul hq2 hw2 (sq_nonneg w) (by norm_num:(0:ℝ)≤6^2)
    have hbig:=mul_le_mul hp hM2 (by positivity:(0:ℝ)≤225^2) (sq_nonneg Real.pi)
    nlinarith only [hprod,hbig]
end
end Zt
namespace Z14
open Finset ZMod Complex Z13
noncomputable section
lemma char_two_one: stdAddChar (1:ZMod 2)=(-1:ℂ):= by
  rw [show (1:ZMod 2)=((1:ℤ):ZMod 2) by decide,ZMod.stdAddChar_coe]
  norm_num
  rw [show 2*(Real.pi:ℂ)*I/2=(Real.pi:ℂ)*I by ring,exp_pi_mul_I]
lemma char_four_one: stdAddChar (1:ZMod 4)=I:= by
  rw [show (1:ZMod 4)=((1:ℤ):ZMod 4) by decide,ZMod.stdAddChar_coe]
  norm_num
  rw [show 2*(Real.pi:ℂ)*I/4=(Real.pi:ℂ)/2*I by ring,exp_pi_div_two_mul_I]
lemma char_four_three: stdAddChar (3:ZMod 4)= -I:= by
  rw [show (3:ZMod 4)=(1+1+1:ZMod 4) by decide,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,char_four_one]
  rw [Complex.I_mul_I]; ring
lemma unit2_one (a:ZMod 2) (ha:IsUnit a): a=1:= by
  have h:(a.val).Coprime 2:= (ZMod.isUnit_iff_coprime a.val 2).mp (by simpa using ha)
  have hb:a.val<2:=ZMod.val_lt a
  interval_cases hval:a.val <;> norm_num at h
  rw [←ZMod.natCast_zmod_val a,hval]
  rfl
lemma unit4_odd (a:ZMod 4) (ha:IsUnit a): a=1∨a=3:= by
  have h:(a.val).Coprime 4:= (ZMod.isUnit_iff_coprime a.val 4).mp (by simpa using ha)
  have hb:a.val<4:=ZMod.val_lt a
  interval_cases hval:a.val <;> norm_num at h
  · left; rw [←ZMod.natCast_zmod_val a,hval]; rfl
  · right; rw [←ZMod.natCast_zmod_val a,hval]; rfl
lemma coeff2_zero (a:ZMod 2) (ha:IsUnit a): coeff 2 a 0=0:= by
  rw [unit2_one a ha]
  unfold coeff
  rw [show (univ:Finset (ZMod 2))={0,1} by decide]
  rw [sum_insert (by decide),sum_singleton]
  simp [char_two_one]
lemma coeff4_zero_one: coeff 4 1 0=2+2*I:= by
  unfold coeff
  rw [show (univ:Finset (ZMod 4))={0,1,2,3} by decide]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h2:(2:ZMod 4)^2=0:=by decide
  have h3:(3:ZMod 4)^2=1:=by decide
  simp [h2,h3,char_four_one]
  ring
lemma coeff4_zero_three: coeff 4 3 0=2-2*I:= by
  unfold coeff
  rw [show (univ:Finset (ZMod 4))={0,1,2,3} by decide]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h2:(2:ZMod 4)^2=0:=by decide
  have h3:(3:ZMod 4)^2=1:=by decide
  simp [h2,h3,char_four_three]
  ring
end
end Z14
namespace Zy
open Real Complex ZMod Z1q Zq Zt Z13 Z12 Z16
noncomputable section
variable (q: ℕ) [NeZero q]
lemma qpos: (0:ℝ)<q:= by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
lemma coeff_bound (a b:ZMod q) (ha:IsUnit a): ‖coeff q a b‖≤ mu q*q:= by
  have hq:=qpos q
  have hqN:0<q:=Nat.pos_of_ne_zero (NeZero.ne q)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mu_nonneg q) hq.le)).mp
  rw [mul_pow,mu_sq q hqN]
  have he: (if Odd q then (1:ℝ) else 2)/(q:ℝ)*(q:ℝ)^2 = (if Odd q then 1 else 2)*(q:ℝ):= by field_simp [hq.ne'] <;> ring
  rw [he]
  split
  · simpa using normSq_bound_odd q a b ha (by assumption)
  · exact normSq_bound q a b ha
lemma P_norm (s:ℝ): ‖P s‖=1/Real.sqrt (w s):= by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [P_normSq,div_pow,Real.sq_sqrt (w_pos s).le,one_pow]
lemma integral_lambda (M s:ℝ) (hM:0<M): Real.sqrt (Real.pi/lam q M s)=(q:ℝ)*w s/(Real.sqrt Real.pi*M):= by
  have hq:=qpos q
  have hw:=w_pos s
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (div_nonneg Real.pi_pos.le (lam_pos q M s hM).le),div_pow,mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le]
  unfold lam
  field_simp [hq.ne',hw.ne',hM.ne',Real.pi_pos.ne'] <;> ring
set_option maxHeartbeats 250000 in
lemma residual_bound (a:ZMod q) (M s:ℝ) (hM:0<M) (ha:IsUnit a):
    ‖(P s/(q:ℂ))*((∑' n:ℤ,coeff q a ((-n:ℤ):ZMod q)*Z33.dual q (A M s) n)-coeff q a 0)‖
      ≤ mu q*(q:ℝ)*Real.sqrt (w s)/(Real.sqrt Real.pi*M):= by
  have hq:=qpos q
  have hrem:=remainder_bound q a M s hM ha (mu q*q) (mul_nonneg (mu_nonneg q) hq.le) (fun b=>coeff_bound q a b ha)
  have hsum:=integral_bound (lam q M s) (lam_pos q M s hM)
  have hsum2: 2*(∑' n:ℕ,f (lam q M s) (n+1:ℕ))≤ Real.sqrt (Real.pi/lam q M s):= by linarith only [hsum]
  have hrem': ‖(∑' n:ℤ,coeff q a ((-n:ℤ):ZMod q)*Z33.dual q (A M s) n)-coeff q a 0‖≤(mu q*q)*Real.sqrt (Real.pi/lam q M s):= hrem.trans (mul_le_mul_of_nonneg_left hsum2 (mul_nonneg (mu_nonneg q) hq.le))
  rw [norm_mul,norm_div,P_norm,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hrem' (by positivity)).trans_eq
  rw [integral_lambda q M s hM]
  have hw:=Real.sqrt_pos.mpr (w_pos s)
  have he: w s/Real.sqrt (w s)=Real.sqrt (w s):= by
    apply (div_eq_iff hw.ne').mpr
    rw [←pow_two,Real.sq_sqrt (w_pos s).le]
  calc
    _ = mu q*(q:ℝ)*(w s/Real.sqrt (w s))/(Real.sqrt Real.pi*M):= by field_simp [hq.ne',hw.ne',hM.ne',(Real.sqrt_pos.mpr Real.pi_pos).ne'] <;> ring
    _ = _:= by rw [he]
lemma lead_bound (a:ZMod q) (s:ℝ) (ha:IsUnit a):
    ‖(P s/(q:ℂ))*coeff q a 0‖≤ mu q/Real.sqrt (w s):= by
  have hq:=qpos q
  rw [norm_mul,norm_div,P_norm,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (coeff_bound q a 0 ha) (by positivity)).trans_eq
  field_simp [hq.ne',(Real.sqrt_pos.mpr (w_pos s)).ne'] <;> ring
set_option maxHeartbeats 250000 in
lemma small_gauss_tail (l:ℝ) (hl:30≤ l): 2*(∑' n:ℕ,f l (n+1:ℕ))≤0.00001:= by
  let u:=Real.exp (-l)
  have hu0:0≤ u:=Real.exp_nonneg _
  have hu1:u<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have he1:Real.exp (-1)≤1/2:= by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  have he30:Real.exp (-30)≤(1/2:ℝ)^30:= by
    rw [show (-30:ℝ)=(30:ℕ)*(-1:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) he1 30
  have hu:u≤1/1000000:= by
    have h:= (Real.exp_le_exp.mpr (show -l≤ -30 by linarith)).trans he30
    exact h.trans (by norm_num)
  have hsum: Summable (fun n:ℕ=>f l (n+1:ℕ)):= (f_summable_nat l (by linarith)).comp_injective (fun i j h=>by omega)
  have hgeom: Summable (fun n:ℕ=>u^(n+1)):= ((summable_geometric_of_lt_one hu0 hu1).mul_left u).congr (fun n=>by rw [pow_succ'])
  have hcomparison: (∑' n:ℕ,f l (n+1:ℕ))≤∑' n:ℕ,u^(n+1):= by
    apply Summable.tsum_le_tsum _ hsum hgeom
    intro n
    unfold f u
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have h: (n:ℝ)+1≤((n:ℝ)+1)^2:= by nlinarith [sq_nonneg (n:ℝ)]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤ l by linarith)]
  have hg: (∑' n:ℕ,u^(n+1))=u/(1-u):= by
    simp_rw [pow_succ',tsum_mul_left]
    rw [tsum_geometric_of_lt_one hu0 hu1,div_eq_mul_inv]
  rw [hg] at hcomparison
  have hb: u/(1-u)≤0.000005:= (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith only [hcomparison,hb]
set_option maxHeartbeats 250000 in
lemma residual_tiny (a:ZMod q) (M s:ℝ) (hM:0<M) (ha:IsUnit a) (hl:30≤ lam q M s):
    ‖(P s/(q:ℂ))*((∑' n:ℤ,coeff q a ((-n:ℤ):ZMod q)*Z33.dual q (A M s) n)-coeff q a 0)‖≤0.00001:= by
  have hq:=qpos q
  have hrem:=remainder_bound q a M s hM ha (mu q*q) (mul_nonneg (mu_nonneg q) hq.le) (fun b=>coeff_bound q a b ha)
  have hsum:=small_gauss_tail (lam q M s) hl
  have hrem': ‖(∑' n:ℤ,coeff q a ((-n:ℤ):ZMod q)*Z33.dual q (A M s) n)-coeff q a 0‖≤(mu q*q)*0.00001:= hrem.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg (mu_nonneg q) hq.le))
  rw [norm_mul,norm_div,P_norm,Complex.norm_natCast]
  have hS:1≤ Real.sqrt (w s):= by rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt (w_ge s)
  have hμ:mu q/Real.sqrt (w s)≤1:= by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (w_pos s))).mpr
    simpa only [one_mul] using ((mu_le_one q (Nat.pos_of_ne_zero (NeZero.ne q))).trans hS)
  calc
    _ ≤ (1/Real.sqrt (w s)/(q:ℝ))*((mu q*q)*0.00001):= mul_le_mul_of_nonneg_left hrem' (by positivity)
    _ = (mu q/Real.sqrt (w s))*0.00001:= by field_simp [hq.ne',(Real.sqrt_pos.mpr (w_pos s)).ne'] <;> ring
    _ ≤ _:= by linarith only [hμ]
lemma residual_small (a:ZMod q) (M s:ℝ) (hM:0<M) (ha:IsUnit a) (hl:30≤ lam q M s):
    ‖(P s/(q:ℂ))*((∑' n:ℤ,coeff q a ((-n:ℤ):ZMod q)*Z33.dual q (A M s) n)-coeff q a 0)‖≤0.001:=
  (residual_tiny q a M s hM ha hl).trans (by norm_num)
end
end Zy
namespace Z30
open Real Complex Set Finset MeasureTheory Z16
open Z2j Z1s Z2x Z2a
noncomputable section
def C (M θ:ℝ): ℂ:= ((1/M^2:ℝ):ℂ)-Complex.I*(θ:ℂ)
def theta (M θ:ℝ):ℂ:= ∑' n:ℤ,Complex.exp (-C M θ*(n:ℂ)^2)
def t0 (M:ℝ):ℝ:= ∑' n:ℤ,Real.exp (-(n:ℝ)^2/M^2)
lemma c_re (M θ:ℝ): (C M θ).re=1/M^2:= by
  unfold C
  rw [Complex.sub_re,Complex.ofReal_re]
  simp [Complex.mul_re]
lemma term_re (M θ:ℝ) (n:ℤ):
    (Complex.exp (-C M θ*(n:ℂ)^2)).re =
    Real.exp (-(n:ℝ)^2/M^2)*Real.cos (θ*(n:ℝ)^2):= by
  rw [Complex.exp_re]
  unfold C
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,pow_two]
  ring_nf <;> simp
lemma theta_summable (M θ:ℝ) (hM:0<M): Summable (fun n:ℤ=>Complex.exp (-C M θ*(n:ℂ)^2)):= by
  have h:=shifted_complex_summable (C M θ) (by rw [c_re]; positivity) 0
  simpa using h
lemma theta_re (M θ:ℝ) (hM:0<M):
    (theta M θ).re=∑' n:ℤ,Real.exp (-(n:ℝ)^2/M^2)*Real.cos (θ*(n:ℝ)^2):= by
  unfold theta
  rw [Complex.re_tsum (theta_summable M θ hM)]
  simp_rw [term_re]
set_option maxHeartbeats 250000 in
lemma theta_gap (M θ:ℝ) (hM:0<M):
    t0 M-(theta M θ).re =
      4*(∑' k:ℕ,Real.exp (-((k+1:ℕ):ℝ)^2/M^2)*Real.sin (((k+1:ℕ):ℝ)^2*θ/2)^2):= by
  have hs0: Summable (fun n:ℤ=>Real.exp (-(n:ℝ)^2/M^2)):= by
    convert f_summable_int (1/M^2) (by positivity) using 2
    unfold f
    congr 1 <;> ring
  have hs1: Summable (fun n:ℤ=>Real.exp (-(n:ℝ)^2/M^2)*Real.cos (θ*(n:ℝ)^2)):= by
    apply Summable.of_norm_bounded hs0
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (abs_cos_le_one _)
  unfold t0
  rw [theta_re M θ hM,←Summable.tsum_sub hs0 hs1]
  let g:ℤ→ℝ:=fun n=>Real.exp (-(n:ℝ)^2/M^2)-Real.exp (-(n:ℝ)^2/M^2)*Real.cos (θ*(n:ℝ)^2)
  have hEven:Function.Even g:=by intro n; simp[g]
  have hg:Summable g:=hs0.sub hs1
  change (∑' n:ℤ,g n)=_
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hg]
  rw [tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>g n)]
  have h0:g 0=0:=by simp[g]
  rw [h0,zero_add]
  simp only [two_nsmul]
  have he (k:ℕ): g ((k+1:ℕ):ℤ)=2*(Real.exp (-((k+1:ℕ):ℝ)^2/M^2)*Real.sin (((k+1:ℕ):ℝ)^2*θ/2)^2):= by
    unfold g
    push_cast
    have hcos:=Real.cos_two_mul (((k:ℝ)+1)^2*θ/2)
    rw [show 2*(((k:ℝ)+1)^2*θ/2)=θ*((k:ℝ)+1)^2 by ring] at hcos
    have hs:= Real.sin_sq_add_cos_sq (((k:ℝ)+1)^2*θ/2)
    have hc: Real.cos (θ*((k:ℝ)+1)^2)=1-2*Real.sin (((k:ℝ)+1)^2*θ/2)^2:= by nlinarith only [hcos,hs]
    rw [hc]
    ring
  simp_rw [he,tsum_mul_left]
  ring
lemma t0_lower (M:ℝ) (hM:0<M): Real.sqrt Real.pi*M≤ t0 M:= by
  let c:ℝ:=1/(Real.pi*M^2)
  have hc:0<c:=by dsimp[c]; positivity
  have h:=Real.tsum_exp_neg_mul_int_sq hc
  have harg (n:ℤ): -Real.pi*c*(n:ℝ)^2=-(n:ℝ)^2/M^2:= by
    dsimp[c]; field_simp <;> ring
  simp_rw [harg] at h
  unfold t0
  rw [h]
  have hsum:1≤∑' n:ℤ,Real.exp (-Real.pi/c*(n:ℝ)^2):= by
    have hs:=f_summable_int (Real.pi/c) (by positivity)
    have he (n:ℤ): Real.exp (-Real.pi/c*(n:ℝ)^2)=f (Real.pi/c) n:= by unfold f; congr 1; ring
    simp_rw [he]
    have hh:=hs.sum_le_tsum {0} (fun n _=>f_nonneg _ _)
    simpa [f] using hh
  have hcpr: 1/c^(1/2:ℝ)=Real.sqrt Real.pi*M:= by
    rw [←Real.sqrt_eq_rpow]
    dsimp[c]
    rw [Real.sqrt_div (by norm_num),Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq hM.le,Real.sqrt_one,one_div_div,div_one]
  rw [hcpr]
  simpa using mul_le_mul_of_nonneg_left hsum (show 0≤ Real.sqrt Real.pi*M by positivity)
end
end Z30
namespace Zr
open Real Complex Finset ZMod Z33 Z13 Z2g
noncomputable section
variable (q:ℕ) [NeZero q]
def f (q:ℕ) [NeZero q] (a:ZMod q) (z:ℂ) (n:ℤ):ℂ:=
  coeff q a ((-n:ℤ):ZMod q)*dual q z n
lemma reindex (a:ZMod q) (z:ℂ) (hs:Summable (f q a z)):
    (∑' n:ℤ,f q a z n) =
      ∑ b:ZMod q,coeff q a b*(∑' n:ℤ,dual q z ((q:ℤ)*n-b.val)):= by
  have hneg:Summable (fun n:ℤ=>f q a z (-n)):= hs.comp_injective neg_injective
  calc
    _ = ∑' n:ℤ,f q a z (-n):= ((Equiv.neg ℤ).tsum_eq (f q a z)).symm
    _ = ∑ b:ZMod q,∑' n:ℤ,f q a z (-(q*n+b.val)):= split_sum q (fun n=>f q a z (-n)) hneg
    _ = _:= by
      apply sum_congr rfl
      intro b hb
      unfold f
      have hcast (n:ℤ): ((-(-(↑q*n+↑b.val)):ℤ):ZMod q)=b:= by
        push_cast
        simp
      simp_rw [hcast,tsum_mul_left]
      congr 1
      rw [←(Equiv.neg ℤ).tsum_eq (fun n=>dual q z ((q:ℤ)*n-b.val))]
      apply tsum_congr
      intro n
      congr 1
      change -(q*n+b.val)=q*(-n)-b.val
      ring
lemma twisted_reindexed (a:ZMod q) (z:ℂ) (hz:0<z.re) (hs:Summable (f q a z)):
    (∑' n:ℤ,tw q a z n)=((q:ℂ)⁻¹*pref z)*(∑' n:ℤ,f q a z n):= by
  rw [twisted_split q a z hz,reindex q a z hs]
end
end Zr
namespace Z32
open Real Complex ZMod Finset Z30 Z33 Zq Zr Z13
noncomputable section
variable (q:ℕ) [NeZero q]
lemma theta_term (M β:ℝ) (a:ℕ) (n:ℤ) (hM:0<M):
    Complex.exp (-C M (2*Real.pi*(a:ℝ)/q+β)*(n:ℂ)^2)=
      tw q (a:ZMod q) (A M (M^2*β)) n:= by
  unfold tw C A Z1q.z
  have he:(a:ZMod q)*(n:ZMod q)^2=(((a:ℤ)*n^2:ℤ):ZMod q):= by push_cast; rfl
  rw [he,ZMod.stdAddChar_coe,←Complex.exp_add]
  congr 1
  push_cast
  have hq:(q:ℂ)≠0:=by exact_mod_cast NeZero.ne q
  have hMr:(M:ℂ)≠0:=by exact_mod_cast hM.ne'
  have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_pos.ne'
  field_simp [hq,hMr,hπ]
  ring
lemma transform (M β:ℝ) (a:ℕ) (hM:0<M) (ha:IsUnit (a:ZMod q)):
    theta M (2*Real.pi*(a:ℝ)/q+β)=
      ((q:ℂ)⁻¹*(scale M:ℂ)*Z1q.P (M^2*β))*
        (∑' n:ℤ,Zr.f q (a:ZMod q) (A M (M^2*β)) n):= by
  unfold theta
  simp_rw [theta_term q M β a _ hM]
  rw [twisted_reindexed q (a:ZMod q) _ (A_re M _ hM) (coeff_dual_summable q (a:ZMod q) M _ hM ha),norm_factor M _ hM]
  ring
end
end Z32
namespace Zp
open Real
noncomputable section
def beta (θ:ℝ) (a q:ℕ):ℝ:= θ-2*Real.pi*a/q
lemma arc (M θ:ℝ) (hM:225≤ M) (h0:0≤θ) (hπ:θ≤ Real.pi):
    ∃ a q:ℕ,0<q ∧ (q:ℝ)≤ M ∧ 2*a≤ q ∧ a.Coprime q ∧
      (q:ℝ)*|M^2*beta θ a q|≤6.32*M:= by
  let ξ:=θ/(2*Real.pi)
  have hx0:0≤ξ:=by dsimp[ξ]; positivity
  have hx1:ξ≤1/2:=by
    dsimp[ξ]
    apply (div_le_iff₀ (by positivity:(0:ℝ)<2*Real.pi)).mpr
    linarith
  let N:=⌊M⌋₊
  have hN:225≤ N:=by
    apply (Nat.le_floor_iff (by linarith)).mpr
    exact hM
  have hN1:M<(N:ℝ)+1:=Nat.lt_floor_add_one M
  obtain ⟨r,hr,hrden⟩:=Real.exists_rat_abs_sub_le_and_den_le ξ (show 0<N by omega)
  have hq0:0<r.den:=Rat.pos r
  have hqR:(0:ℝ)<r.den:=by exact_mod_cast hq0
  rw [Rat.cast_def] at hr
  have hN2:(225:ℝ)≤ N:=by exact_mod_cast hN
  have hNpos:(0:ℝ)<(N:ℝ)+1:=by positivity
  have he: |ξ*(r.den:ℝ)-(r.num:ℝ)|≤1/((N:ℝ)+1):= by
    have h:=mul_le_mul_of_nonneg_right hr hqR.le
    have hmul: |ξ-(r.num:ℝ)/(r.den:ℝ)| * (r.den:ℝ)=|ξ*(r.den:ℝ)-(r.num:ℝ)|:= by
      calc
        _ = |(ξ-(r.num:ℝ)/(r.den:ℝ))*(r.den:ℝ)|:= by conv_rhs => rw [abs_mul,abs_of_pos hqR]
        _ = _:= by congr 1; field_simp [hqR.ne']
    rw [hmul] at h
    have heq: 1 / (((N:ℝ)+1)*(r.den:ℝ)) * (r.den:ℝ)=1/((N:ℝ)+1):= by field_simp [hqR.ne',hNpos.ne']
    rwa [heq] at h
  have he': |ξ*(r.den:ℝ)-(r.num:ℝ)|<1/2:= he.trans_lt
    ((div_lt_iff₀ hNpos).mpr (by linarith))
  have hnum0:0≤ r.num:= by
    by_contra hn
    have hh:(r.num:ℝ)≤ -1:= by exact_mod_cast (show r.num≤ -1 by omega)
    have h:=(abs_lt.mp he').2
    linarith [mul_nonneg hx0 hqR.le]
  have hnum1: 2*r.num≤(r.den:ℤ):= by
    by_contra hn
    have hh:(r.den:ℝ)+1≤2*(r.num:ℝ):= by exact_mod_cast (show (r.den:ℤ)+1≤2*r.num by omega)
    have h:=(abs_lt.mp he').1
    linarith [mul_le_mul_of_nonneg_right hx1 hqR.le]
  let a:=r.num.natAbs
  have ha:(a:ℤ)=r.num:= Int.natAbs_of_nonneg hnum0
  have haR:(a:ℝ)=(r.num:ℝ):= by exact_mod_cast ha
  have hMq:(r.den:ℝ)≤ M:=(by exact_mod_cast hrden: (r.den:ℝ)≤ N).trans (Nat.floor_le (by linarith))
  refine ⟨a,r.den,hq0,hMq,?_,r.reduced,?_⟩
  · exact_mod_cast (show 2*(a:ℤ)≤ r.den by rw [ha]; exact hnum1)
  unfold beta
  have hβ: (r.den:ℝ)*|M^2*(θ-2*Real.pi*(a:ℝ)/r.den)| =
    2*Real.pi*M^2*|ξ*(r.den:ℝ)-(r.num:ℝ)|:= by
    have hπM: 0≤2*Real.pi*M^2:= by positivity
    calc
      _ = |(r.den:ℝ)*(M^2*(θ-2*Real.pi*(a:ℝ)/r.den))|:= by conv_rhs => rw [abs_mul,abs_of_pos hqR]
      _ = |(2*Real.pi*M^2)*(ξ*(r.den:ℝ)-(r.num:ℝ))|:= by
        congr 1
        dsimp[ξ]
        rw [←haR]
        field_simp [hqR.ne',Real.pi_pos.ne']
        <;> ring
      _ = _:= by rw [abs_mul,abs_of_nonneg hπM]
  rw [hβ]
  have h:= mul_le_mul_of_nonneg_left he (show 0≤2*Real.pi*M^2 by positivity)
  apply h.trans
  rw [mul_one_div]
  apply (div_le_iff₀ hNpos).mpr
  have hp:2*Real.pi≤6.32:=by linarith [Real.pi_lt_d4]
  have hM0:(0:ℝ)≤ M:=by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg M),mul_le_mul_of_nonneg_left hN1.le (show 0≤6.32*M by positivity)]
end
end Zp
namespace Zv
open Real Complex ZMod Z1q Zq Zt Zy Zp Z30 Z32 Z13 Z14
noncomputable section
variable (q:ℕ) [NeZero q]
def L (a:ZMod q) (s:ℝ):ℂ:= (P s/(q:ℂ))*coeff q a 0
def R (a:ZMod q) (M s:ℝ):ℂ:= (P s/(q:ℂ))*((∑' n:ℤ,coeff q a ((-n:ℤ):ZMod q)*Z33.dual q (A M s) n)-coeff q a 0)
lemma split_theta (M β:ℝ) (a:ℕ) (hM:0<M) (ha:IsUnit (a:ZMod q)):
    (theta M (2*Real.pi*(a:ℝ)/q+β)).re=(scale M)*((L q (a:ZMod q) (M^2*β)).re+(R q (a:ZMod q) M (M^2*β)).re):= by
  rw [transform q M β a hM ha]
  have he: ((q:ℂ)⁻¹*(scale M:ℂ)*P (M^2*β))*(∑' n:ℤ,Zr.f q (a:ZMod q) (A M (M^2*β)) n)=
      (scale M:ℂ)*(L q (a:ZMod q) (M^2*β)+R q (a:ZMod q) M (M^2*β)):= by
    unfold L R Zr.f
    ring
  rw [he,Complex.re_ofReal_mul,Complex.add_re]
lemma lead_re_le (a:ZMod q) (s:ℝ) (ha:IsUnit a): (L q a s).re≤ mu q/Real.sqrt (w s):=
  (Complex.re_le_norm _).trans (lead_bound q a s ha)
lemma small_mu (hq5:5≤ q) (hq6:q≠6): mu q≤ 0.5:= by
  have h:=bulk_lead q 4 (Nat.pos_of_ne_zero (NeZero.ne q)) (by norm_num) (Or.inr (Or.inr ⟨hq5,hq6,by norm_num⟩))
  rw [show Real.sqrt (4:ℝ)=2 by norm_num] at h
  linarith only [h]
lemma mu36 (h:q=3∨q=6): mu q≤ 0.578:= by
  apply (sq_le_sq₀ (mu_nonneg q) (by norm_num)).mp
  rw [mu_sq q (Nat.pos_of_ne_zero (NeZero.ne q))]
  rcases h with rfl|rfl <;> norm_num
lemma lead2 (a:ZMod 2) (s:ℝ) (ha:IsUnit a): L 2 a s=0:= by
  unfold L
  rw [coeff2_zero a ha,mul_zero]
lemma lead4 (a:ZMod 4) (s:ℝ) (ha:IsUnit a): (L 4 a s).re≤ 0.6:= by
  rcases unit4_odd a ha with rfl|rfl
  · unfold L
    rw [coeff4_zero_one]
    have he: P s/(4:ℂ)*(2+2*Complex.I)=(1+Complex.I)/2*P s:=by ring
    norm_num only [Nat.cast_ofNat]
    rw [he]
    linarith only [(q4_real s).1]
  · unfold L
    rw [coeff4_zero_three]
    have he: P s/(4:ℂ)*(2-2*Complex.I)=(1-Complex.I)/2*P s:=by ring
    norm_num only [Nat.cast_ofNat]
    rw [he]
    linarith only [(q4_real s).2]
lemma small_lead_bound (a:ZMod q) (s c:ℝ) (ha:IsUnit a) (hc:mu q≤ c): (L q a s).re≤ c:= by
  have hs:1≤ Real.sqrt (w s):= by rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt (w_ge s)
  exact (lead_re_le q a s ha).trans ((div_le_self (mu_nonneg q) hs).trans hc)
set_option maxHeartbeats 250000 in
lemma far_cases (M θ:ℝ) (a:ℕ) (hM:225≤ M) (hMq:(q:ℝ)≤ M) (ha2:2*a≤ q) (ha:IsUnit (a:ZMod q))
    (hfar:4/M^2≤ θ) (hbeta:(q:ℝ)*|M^2*beta θ a q|≤ 6.32*M):
    (theta M θ).re≤ scale M*0.395 ∨
    (q=4 ∧ |beta θ a q|≤ 16/M^2 ∧ (theta M θ).re≤ scale M*0.601) ∨
    ((q=3∨q=6) ∧ |beta θ a q|≤ 16/M^2 ∧ (theta M θ).re≤ scale M*0.579) ∨
    (5≤ q ∧ q≤ 31 ∧ q≠6 ∧ |beta θ a q|≤ 4/M^2 ∧ (theta M θ).re≤ scale M*0.501) ∨
    (q=1 ∧ a=0 ∧ |beta θ a q|≤ 16/M^2 ∧ (theta M θ).re≤ scale M*0.501):= by
  let s:=M^2*beta θ a q
  let W:=w s
  have hM0:0<M:=by linarith
  have hq:=qpos q
  have hqN:0<q:=Nat.pos_of_ne_zero (NeZero.ne q)
  have hW:=w_ge s
  have hW2:=w_sq s
  have hWq:(q:ℝ)*W≤ 7.32*M:= by
    have h:=mul_le_mul_of_nonneg_left (w_le s) hq.le
    change (q:ℝ)*w s≤ 7.32*M
    change (q:ℝ)*w s≤(q:ℝ)*(1+|s|) at h
    change (q:ℝ)*|s|≤ 6.32*M at hbeta
    linarith only [h,hbeta,hMq]
  have hsplit: (theta M θ).re=scale M*((L q (a:ZMod q) s).re+(R q (a:ZMod q) M s).re):= by
    have hh:=split_theta q M (beta θ a q) a hM0 ha
    rwa [show 2*Real.pi*(a:ℝ)/q+beta θ a q=θ by unfold beta; ring] at hh
  have hscale: 0≤ scale M:=by unfold scale; positivity
  have hβbound (B:ℝ) (hB:0≤ B) (h:B≥ W): |beta θ a q|≤ B/M^2:= by
    apply (le_div_iff₀ (by positivity)).mpr
    have hS:|s|≤ W:= by
      apply (sq_le_sq₀ (abs_nonneg _) (w_pos s).le).mp
      rw [sq_abs]; linarith only [hW2]
    have he: |s|=|beta θ a q| *M^2:= by dsimp[s]; rw [abs_mul,abs_of_nonneg (sq_nonneg M),mul_comm]
    rw [he] at hS
    exact hS.trans h
  have hlead: (L q (a:ZMod q) s).re≤ mu q/Real.sqrt W:= lead_re_le q _ _ ha
  have hR: (R q (a:ZMod q) M s).re≤ 0.145:= (Complex.re_le_norm _).trans ((residual_bound q _ M s hM0 ha).trans (remainder_general M W q hM hqN hW hWq))
  by_cases hb:32≤ q ∨ 16≤ W ∨ (5≤ q ∧ q≠6 ∧ 4≤ W)
  · left
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (by linarith only [hlead,hR,bulk_lead q W hqN hW hb]) hscale
  · push_neg at hb
    obtain ⟨hq32,hW16,hother⟩:=hb
    have hsmall:(q≤ 31∧W≤ 4)∨(q≤ 6∧W≤ 16):=by
      by_cases hn: q≤ 6
      · exact Or.inr ⟨hn,hW16.le⟩
      · exact Or.inl ⟨by omega,(hother (by omega) (by omega)).le⟩
    have hR': (R q (a:ZMod q) M s).re≤ 0.001:= (Complex.re_le_norm _).trans (residual_small q _ M s hM0 ha (lambda_large_small M W q hM hqN (w_pos s) hsmall))
    have hresult (c:ℝ) (hL:(L q (a:ZMod q) s).re≤ c): (theta M θ).re≤ scale M*(c+0.001):= by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left (add_le_add hL hR') hscale
    by_cases h2:q=2
    · subst q
      left
      rw [hsplit,lead2 _ _ ha,Complex.zero_re,zero_add]
      exact mul_le_mul_of_nonneg_left (hR'.trans (by norm_num)) hscale
    by_cases h4:q=4
    · right; left
      refine ⟨h4,hβbound 16 (by norm_num) hW16.le,?_⟩
      subst q
      simpa only [show (0.6:ℝ)+0.001=0.601 by norm_num] using hresult 0.6 (lead4 _ _ ha)
    by_cases h36:q=3∨q=6
    · right; right; left
      exact ⟨h36,hβbound 16 (by norm_num) hW16.le,by simpa only [show (0.578:ℝ)+0.001=0.579 by norm_num] using hresult 0.578 (small_lead_bound q _ _ _ ha (mu36 q h36))⟩
    by_cases h1:q=1
    · right; right; right; right
      have ha0:a=0:=by omega
      have hβ:beta θ a q=θ:=by simp[beta,ha0]
      have hs0:4≤ s:=by
        dsimp[s];rw[hβ]
        have hh:4≤ θ*M^2:=(div_le_iff₀ (by positivity)).mp hfar
        nlinarith only [hh]
      have hW4:4≤ W:=by nlinarith only [hW2,(w_pos s),pow_le_pow_left₀ (by norm_num:(0:ℝ)≤ 4) hs0 2]
      have hsqrt:2≤ Real.sqrt W:=by rw [←show Real.sqrt (4:ℝ)=2 by norm_num];exact Real.sqrt_le_sqrt hW4
      have hL:(L q (a:ZMod q) s).re≤ 0.5:=hlead.trans ((div_le_iff₀ (Real.sqrt_pos.mpr (w_pos s))).mpr (by linarith [mu_le_one q hqN]))
      exact ⟨h1,ha0,hβbound 16 (by norm_num) hW16.le,by simpa only [show (0.5:ℝ)+0.001=0.501 by norm_num] using hresult 0.5 hL⟩
    · right; right; right; left
      have hq5:5≤ q:=by omega
      have hq6:q≠6:=by tauto
      have hw4:W<4:=hother hq5 hq6
      exact ⟨hq5,by omega,hq6,hβbound 4 (by norm_num) hw4.le,by simpa only [show (0.5:ℝ)+0.001=0.501 by norm_num] using hresult 0.5 (small_lead_bound q _ _ _ ha (small_mu q hq5 hq6))⟩
end
end Zv
namespace Z31
open Real Complex Finset Z30 Z2j Z1s Z2x Z16 Z26
noncomputable section
def v (M θ:ℝ) (k:ℕ):ℝ:= Real.exp (-(k:ℝ)^2/M^2)*Real.sin ((k:ℝ)^2*θ/2)^2
lemma v_nonneg (M θ:ℝ) (k:ℕ): 0≤ v M θ k:= by unfold v; positivity
lemma v_le_exp (M θ:ℝ) (k:ℕ): v M θ k≤ Real.exp (-(k:ℝ)^2/M^2):= by
  unfold v
  apply mul_le_of_le_one_right (Real.exp_nonneg _)
  nlinarith [Real.sin_sq_add_cos_sq ((k:ℝ)^2*θ/2),sq_nonneg (Real.cos ((k:ℝ)^2*θ/2))]
lemma v_summable (M θ:ℝ) (hM:0<M): Summable (v M θ):= by
  apply Summable.of_nonneg_of_le (v_nonneg M θ) (v_le_exp M θ)
  convert f_summable_nat (1/M^2) (by positivity) using 2
  unfold f; congr 1 <;> ring
lemma tail_step' (M θ:ℝ) (K j:ℕ) (hM:0<M) (hK:4*M≤ K):
    v M θ (K+j+1)≤ Real.exp (-16)*Real.exp (-(8/M)*((j+1:ℕ):ℝ)):= by
  apply (v_le_exp _ _ _).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1: (4*M+((j+1:ℕ):ℝ))≤((K+j+1:ℕ):ℝ):= by push_cast; linarith
  have hh:=pow_le_pow_left₀ (by positivity:0≤4*M+((j+1:ℕ):ℝ)) h1 2
  have h2: 16*M^2+8*M*((j+1:ℕ):ℝ)≤((K+j+1:ℕ):ℝ)^2:= by nlinarith only [hh,sq_nonneg ((j+1:ℕ):ℝ)]
  have h3:= div_le_div_of_nonneg_right h2 (sq_nonneg M)
  have h4: (16*M^2+8*M*((j+1:ℕ):ℝ))/M^2=16+(8/M)*((j+1:ℕ):ℝ):= by field_simp <;> ring
  rw [h4] at h3
  rw [neg_div]
  linarith only [h3]
set_option maxHeartbeats 250000 in
lemma tail_bound (M θ:ℝ) (K:ℕ) (hM:0<M) (hK:4*M≤ K):
    (∑' j:ℕ,v M θ (K+j+1))≤ M/8*Real.exp (-16):= by
  let u:=Real.exp (-(8/M))
  have hu0:0≤ u:=Real.exp_nonneg _
  have hu1:u<1:=Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity: 0<8/M))
  have hu: u/(1-u)≤ M/8:= by
    apply (div_le_iff₀ (by linarith)).mpr
    have he: 1+8/M≤ Real.exp (8/M):= by linarith [Real.add_one_le_exp (8/M)]
    have he': u*(1+8/M)≤1:= by
      have hh:=mul_le_mul_of_nonneg_left he hu0
      dsimp[u] at hh
      rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
      exact hh
    have hh:=mul_le_mul_of_nonneg_right he' (show 0≤ M/8 by positivity)
    have heq: u*(1+8/M)*(M/8)=u*(M/8+1):= by field_simp <;> ring
    rw [heq] at hh
    nlinarith only [hh]
  have hs: Summable (fun j:ℕ=>Real.exp (-16)*u^(j+1)):=
    ((summable_geometric_of_lt_one hu0 hu1).mul_left u).mul_left (Real.exp (-16)) |>.congr (fun j=>by rw [pow_succ'])
  have hv: Summable (fun j:ℕ=>v M θ (K+j+1)):= (v_summable M θ hM).comp_injective (fun i j h=>by omega)
  calc
    _ ≤ ∑' j:ℕ,Real.exp (-16)*u^(j+1):= by
      apply Summable.tsum_le_tsum _ hv hs
      intro j
      have h:=tail_step' M θ K j hM hK
      have he: u^(j+1)=Real.exp (-(8/M)*((j+1:ℕ):ℝ)):= by
        dsimp[u]
        rw [←Real.exp_nat_mul]
        congr 1 <;> ring
      rwa [he]
    _ = Real.exp (-16)*(u/(1-u)):= by
      simp_rw [pow_succ',tsum_mul_left]
      rw [tsum_geometric_of_lt_one hu0 hu1,div_eq_mul_inv]
    _ ≤ _:= by linarith only [mul_le_mul_of_nonneg_left hu (Real.exp_nonneg (-16))]
set_option maxHeartbeats 250000 in
lemma theta_norm_bound (M θ:ℝ) (K:ℕ) (hM:0<M) (hK:4*M≤ K):
    ‖∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)‖ ≤
      Real.exp (-(t0 M-(theta M θ).re)/8+0.00000001*M):= by
  have hP:= prod_norm_upper (Icc 1 K) (p M) (fun k=>(k:ℝ)^2*θ)
  have hS: (∑ k∈Icc 1 K,v M θ k)≤∑ k∈Icc 1 K,y (p M k) ((k:ℝ)^2*θ):= by
    apply sum_le_sum
    intro k hk
    have hh:=pvar_lower M k
    unfold v y
    have he:= mul_le_mul_of_nonneg_right hh (sq_nonneg (Real.sin ((k:ℝ)^2*θ/2)))
    nlinarith only [he]
  apply hP.trans
  apply Real.exp_le_exp.mpr
  have hgap:=theta_gap M θ hM
  have hshift: Summable (fun n:ℕ=>v M θ (n+1)):= (v_summable M θ hM).comp_injective (fun i j h=>by omega)
  have hfull: (∑' n:ℕ,v M θ (n+1)) = (∑ k∈Icc 1 K,v M θ k)+(∑' j:ℕ,v M θ (K+j+1)):= by
    rw [←hshift.sum_add_tsum_nat_add K,Z26.sum_shift]
    congr 1
    apply tsum_congr
    intro j
    rw [Nat.add_comm j K]
  have ht:= tail_bound M θ K hM hK
  have he: Real.exp (-16)≤(0.368:ℝ)^16:= by
    rw [show (-16:ℝ)=(16:ℕ)*(-1:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_one_upper 16
  have hnum: Real.exp (-16)≤0.00000016:= by norm_num at he ⊢; linarith
  change t0 M-(theta M θ).re=4*(∑' n:ℕ,v M θ (n+1)) at hgap
  rw [hfull] at hgap
  nlinarith only [hgap,hS,ht,mul_le_mul_of_nonneg_left hnum (show 0≤ M/8 by positivity)]
end
end Z31
namespace Zs
open Real Finset Set MeasureTheory
open scoped Interval
noncomputable section
def pulse (c r A:ℝ): ℝ→ℝ:= (Set.Icc (c-r) (c+r)).indicator (fun _=>A)
lemma pulse_nonneg (c r A x:ℝ) (hA:0≤ A): 0≤ pulse c r A x:= by
  by_cases h:x∈Set.Icc (c-r) (c+r) <;> simp [pulse,h,hA]
lemma pulse_integrable (c r A:ℝ): Integrable (pulse c r A) volume:= by
  unfold pulse
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  exact integrableOn_const measure_Icc_lt_top.ne (by simp)
lemma pulse_int (c r A a b:ℝ) (hr:0≤ r) (hA:0≤ A) (hab:a≤ b):
    (∫ x in a..b,pulse c r A x)≤ 2*r*A:= by
  rw [intervalIntegral.integral_of_le hab]
  apply (setIntegral_le_integral (pulse_integrable c r A) (Filter.Eventually.of_forall (fun x=>pulse_nonneg c r A x hA))).trans
  unfold pulse
  rw [integral_indicator_const A measurableSet_Icc,smul_eq_mul]
  unfold Measure.real
  rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  ring_nf
  exact le_rfl
set_option maxHeartbeats 500000 in
lemma cover_integral {ι:Type*} (s:Finset ι) (c r A:ι→ℝ) (bulk a b:ℝ) (f:ℝ→ℝ)
    (hab:a≤ b) (hf:Continuous f) (hbulk:0≤ bulk) (hr:∀ i∈s,0≤ r i) (hA:∀ i∈s,0≤ A i)
    (hcover:∀ x∈Icc a b,f x≤ bulk ∨ ∃ i∈s,x∈Icc (c i-r i) (c i+r i) ∧ f x≤ A i):
    (∫ x in a..b,f x)≤ bulk*(b-a)+∑ i∈s,2*r i*A i:= by
  let F:ℝ→ℝ:=fun x=>bulk+∑ i∈s,pulse (c i) (r i) (A i) x
  have hP: ∀ i∈s,IntervalIntegrable (pulse (c i) (r i) (A i)) volume a b:= by
    intro i hi
    exact (pulse_integrable _ _ _).intervalIntegrable
  have hC: IntervalIntegrable (fun _:ℝ=>bulk) volume a b:= continuous_const.intervalIntegrable _ _
  have hsumI: IntervalIntegrable (fun x:ℝ=>∑ i∈s,pulse (c i) (r i) (A i) x) volume a b:= by
    have heq: (∑ i∈s,pulse (c i) (r i) (A i))=(fun x:ℝ=>∑ i∈s,pulse (c i) (r i) (A i) x):= by
      funext x
      simp only [Finset.sum_apply]
    rw [←heq]
    exact IntervalIntegrable.sum s hP
  have hI: IntervalIntegrable F volume a b:= hC.add hsumI
  have hp: ∀ x∈Icc a b,f x≤ F x:= by
    intro x hx
    rcases hcover x hx with hb|⟨i,hi,hxi,hfi⟩
    · apply hb.trans
      dsimp[F]
      exact le_add_of_nonneg_right (sum_nonneg (fun i hi=>pulse_nonneg _ _ _ _ (hA i hi)))
    · have he:pulse (c i) (r i) (A i) x=A i:= by unfold pulse; exact indicator_of_mem hxi _
      have hsum: pulse (c i) (r i) (A i) x≤∑ j∈s,pulse (c j) (r j) (A j) x:=
        single_le_sum (fun j hj=>pulse_nonneg _ _ _ _ (hA j hj)) hi
      rw [he] at hsum
      dsimp[F]
      linarith only [hfi,hsum,hbulk]
  have hi:=intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _) hI hp
  apply hi.trans
  unfold F
  rw [intervalIntegral.integral_add hC hsumI,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_finsetSum hP]
  rw [mul_comm (b-a)]
  exact add_le_add (le_refl _) (sum_le_sum (fun i hi=>pulse_int (c i) (r i) (A i) a b (hr i hi) (hA i hi) hab))
end
end Zs
namespace Zx
open Real Complex Finset Set MeasureTheory Zs Z1t Z2a
open scoped Interval
noncomputable section
abbrev I:= Fin 4 ⊕ (Fin 31 × Fin 16)
def c (M:ℝ): I→ℝ
  | .inl i => ![8/M^2,2*Real.pi/3,Real.pi/2,Real.pi/3] i
  | .inr i => 2*Real.pi*(i.2.val:ℝ)/(i.1.val+1)
def r (M:ℝ): I→ℝ
  | .inl i => ![8/M^2,16/M^2,16/M^2,16/M^2] i
  | .inr _ => 4/M^2
def amp (M:ℝ): I→ℝ
  | .inl i => ![17/M^2*Real.exp (-0.0886*M),2*Real.exp (-0.093*M),2*Real.exp (-0.0883*M),2*Real.exp (-0.093*M)] i
  | .inr _ => 2*Real.exp (-0.1105*M)
lemma r_nonneg (M:ℝ) (i:I): 0≤ r M i:= by
  rcases i with i|i
  · fin_cases i <;> simp [r] <;> positivity
  · simp [r]; positivity
lemma amp_nonneg (M:ℝ) (i:I): 0≤ amp M i:= by
  rcases i with i|i
  · fin_cases i <;> simp [amp] <;> positivity
  · simp [amp]; positivity
lemma sum_amp (M:ℝ) (hM:0<M):
    (∑ i:I,2*r M i*amp M i)=
      272/M^4*Real.exp (-0.0886*M)+128/M^2*Real.exp (-0.093*M)+
      64/M^2*Real.exp (-0.0883*M)+7936/M^2*Real.exp (-0.1105*M):= by
  rw [Fintype.sum_sum_type]
  rw [Fin.sum_univ_four]
  simp [r,amp,Finset.sum_const]
  field_simp [hM.ne'] <;> ring
set_option maxHeartbeats 250000 in
lemma raw_bound (M:ℝ) (K:ℕ) (hM:0<M) (hπ:4/M^2≤ Real.pi)
    (hcover:∀ θ∈Icc (4/M^2) Real.pi,‖G M K θ‖≤ 2*Real.exp (-0.134*M) ∨
      ∃ i:I,θ∈Icc (c M i-r M i) (c M i+r M i) ∧ ‖G M K θ‖≤ amp M i):
    2*(M^2*sc M)*(∫ θ in 4/M^2..Real.pi,‖G M K θ‖)≤
    4*Real.pi*M^4*Real.sqrt M*Real.exp (-0.134*M)+
    128*M^2*Real.sqrt M*Real.exp (-0.0883*M)+
    16368*M^2*Real.sqrt M*Real.exp (-0.1105*M)+
    544*Real.sqrt M*Real.exp (-0.0886*M)+
    320*M^2*Real.sqrt M*Real.exp (-0.093*M):= by
  have hh:=cover_integral (Finset.univ:Finset I) (c M) (r M) (amp M) (2*Real.exp (-0.134*M)) (4/M^2) Real.pi (fun θ=>‖G M K θ‖)
    hπ (G_norm_cont M K) (by positivity) (fun i _=>r_nonneg M i) (fun i _=>amp_nonneg M i) (by simpa using hcover)
  rw [sum_amp M hM] at hh
  have hbulk:2*Real.exp (-0.134*M)*(Real.pi-4/M^2)≤ 2*Real.pi*Real.exp (-0.134*M):= by
    have h:=mul_le_mul_of_nonneg_left (show Real.pi-4/M^2≤ Real.pi by linarith [show 0≤ 4/M^2 by positivity]) (show 0≤ 2*Real.exp (-0.134*M) by positivity)
    nlinarith only [h]
  have hh':(∫ θ in 4/M^2..Real.pi,‖G M K θ‖)≤ 2*Real.pi*Real.exp (-0.134*M)+272/M^4*Real.exp (-0.0886*M)+128/M^2*Real.exp (-0.093*M)+64/M^2*Real.exp (-0.0883*M)+7936/M^2*Real.exp (-0.1105*M):= by linarith only [hh,hbulk]
  have hm:=mul_le_mul_of_nonneg_left hh' (show 0≤ 2*(M^2*sc M) by unfold sc; positivity)
  have he:2*(M^2*sc M)*(2*Real.pi*Real.exp (-0.134*M)+272/M^4*Real.exp (-0.0886*M)+128/M^2*Real.exp (-0.093*M)+64/M^2*Real.exp (-0.0883*M)+7936/M^2*Real.exp (-0.1105*M))=
    4*Real.pi*M^4*Real.sqrt M*Real.exp (-0.134*M)+544*Real.sqrt M*Real.exp (-0.0886*M)+256*M^2*Real.sqrt M*Real.exp (-0.093*M)+128*M^2*Real.sqrt M*Real.exp (-0.0883*M)+15872*M^2*Real.sqrt M*Real.exp (-0.1105*M):= by unfold sc; field_simp [hM.ne']; ring
  rw [he] at hm
  have hB:0≤ M^2*Real.sqrt M*Real.exp (-0.1105*M):=by positivity
  have hC:0≤ M^2*Real.sqrt M*Real.exp (-0.093*M):=by positivity
  linarith only [hm,hB,hC]
end
end Zx
namespace Zw
open Real Complex Finset Set ZMod Zp Zv Zq Z30 Z31 Zx Z1t Z2j Z2a Z1s
noncomputable section
lemma sqrtpi_lower: (1.772:ℝ)≤ Real.sqrt Real.pi:= by
  apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt Real.pi_pos.le]
  linarith [Real.pi_gt_d4]
lemma exp_bound (M θ d c:ℝ) (K:ℕ) (hM:0<M) (hK:4*M≤(K:ℝ)) (hd:d≤ 1)
    (hRe:(theta M θ).re≤ scale M*d) (hc:c≤(1-d)*1.772/8-0.00000001):
    ‖∏ k∈Finset.Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)‖≤ Real.exp (-c*M):= by
  apply (theta_norm_bound M θ K hM hK).trans
  apply Real.exp_le_exp.mpr
  have hl:=t0_lower M hM
  unfold scale at hRe
  have hgap:(1-d)*(Real.sqrt Real.pi*M)≤ t0 M-(theta M θ).re:=by linarith only [hl,hRe]
  have h1:=mul_le_mul_of_nonneg_left sqrtpi_lower (show 0≤ 1-d by linarith)
  have h2:=mul_le_mul_of_nonneg_right h1 hM.le
  have h3:=mul_le_mul_of_nonneg_right hc hM.le
  nlinarith only [hgap,h2,h3]
lemma fac_two (M θ:ℝ): ‖factor M θ‖≤ 2:= by
  unfold factor
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r_pos M).le,E_norm,mul_one]
  linarith [r_le_one M]
lemma G_bound (M θ d c:ℝ) (K:ℕ) (hM:0<M) (hK:4*M≤(K:ℝ)) (hd:d≤ 1)
    (hRe:(theta M θ).re≤ scale M*d) (hc:c≤(1-d)*1.772/8-0.00000001):
    ‖G M K θ‖≤ 2*Real.exp (-c*M):= by
  unfold G
  change ‖factor M θ* _‖≤ _
  rw [norm_mul]
  exact mul_le_mul (fac_two M θ) (exp_bound M θ d c K hM hK hd hRe hc) (norm_nonneg _) (by norm_num)
lemma G_q1 (M θ:ℝ) (K:ℕ) (hM:0<M) (hK:4*M≤(K:ℝ)) (hθ:0≤ θ) (hθ16:θ≤ 16/M^2)
    (hRe:(theta M θ).re≤ scale M*0.501): ‖G M K θ‖≤ 17/M^2*Real.exp (-0.0886*M):= by
  unfold G
  change ‖factor M θ* _‖≤ _
  rw [norm_mul]
  have hf:=factor_norm M θ hM
  rw [abs_of_nonneg hθ] at hf
  have hf':‖factor M θ‖≤ 17/M^2:= by
    calc
      ‖factor M θ‖ ≤ 1/M^2+θ:= hf
      _ ≤ 1/M^2+16/M^2:= add_le_add_right hθ16 _
      _ = 17/M^2:= by ring
  exact mul_le_mul hf' (exp_bound M θ 0.501 0.0886 K hM hK (by norm_num) hRe (by norm_num)) (norm_nonneg _) (by positivity)
set_option maxHeartbeats 250000 in
lemma cover (M:ℝ) (K:ℕ) (hM:225≤ M) (hK:4*M≤(K:ℝ)):
    ∀ θ∈Set.Icc (4/M^2) Real.pi,‖G M K θ‖≤ 2*Real.exp (-0.134*M) ∨
      ∃ i:Zx.I,θ∈Set.Icc (c M i-Zx.r M i) (c M i+Zx.r M i) ∧ ‖G M K θ‖≤ amp M i:= by
  intro θ hθ
  have hM0:0<M:=by linarith
  have hθ0:0≤ θ:=(by positivity: 0≤ 4/M^2).trans hθ.1
  obtain ⟨a,q,hq,hqM,ha2,hcop,hβ⟩:=arc M θ hM hθ0 hθ.2
  letI: NeZero q:= ⟨by omega⟩
  have hu:IsUnit (a:ZMod q):=(ZMod.isUnit_iff_coprime a q).mpr hcop
  rcases far_cases q M θ a hM hqM ha2 hu hθ.1 hβ with hbulk|h4|h36|hsmall|h1
  · exact Or.inl (G_bound M θ 0.395 0.134 K hM0 hK (by norm_num) hbulk (by norm_num))
  · obtain ⟨rfl,hB,hre⟩:=h4
    have ha:a=1:=by
      have hab: a≤ 2:= by omega
      interval_cases a <;> first | rfl | norm_num at hcop
    right; refine ⟨Sum.inl 2,?_,?_⟩
    · have hh:=abs_le.mp hB
      simp [beta,ha] at hh
      simp [c,Zx.r]
      constructor <;> linarith only [hh.1,hh.2]
    · simpa [amp] using G_bound M θ 0.601 0.0883 K hM0 hK (by norm_num) hre (by norm_num)
  · obtain ⟨hq36,hB,hre⟩:=h36
    rcases hq36 with rfl|rfl
    · have ha:a=1:=by
        have hab: a≤ 1:= by omega
        interval_cases a <;> first | rfl | norm_num at hcop
      right; refine ⟨Sum.inl 1,?_,?_⟩
      · have hh:=abs_le.mp hB
        simp [beta,ha] at hh
        simp [c,Zx.r]
        constructor <;> linarith only [hh.1,hh.2]
      · simpa [amp] using G_bound M θ 0.579 0.093 K hM0 hK (by norm_num) hre (by norm_num)
    · have ha:a=1:=by
        have hab: a≤ 3:= by omega
        interval_cases a <;> first | rfl | norm_num at hcop
      right; refine ⟨Sum.inl 3,?_,?_⟩
      · have hh:=abs_le.mp hB
        simp [beta,ha] at hh
        simp [c,Zx.r]
        constructor <;> linarith only [hh.1,hh.2]
      · simpa [amp] using G_bound M θ 0.579 0.093 K hM0 hK (by norm_num) hre (by norm_num)
  · obtain ⟨hq5,hq31,hq6,hB,hre⟩:=hsmall
    right
    let i:Fin 31:=⟨q-1,by omega⟩
    let j:Fin 16:=⟨a,by omega⟩
    refine ⟨Sum.inr (i,j),?_,?_⟩
    · have hqeq: (i.val:ℝ)+1=q:= by dsimp[i]; rw [Nat.cast_sub (by omega: 1≤ q)]; norm_num
      have hh:=abs_le.mp hB
      unfold beta at hh
      simp [c,Zx.r,i,j,Nat.cast_sub (by omega: 1≤ q)]
      constructor <;> linarith only [hh.1,hh.2]
    · simpa [amp] using G_bound M θ 0.501 0.1105 K hM0 hK (by norm_num) hre (by norm_num)
  · obtain ⟨rfl,rfl,hB,hre⟩:=h1
    have hθ16:θ≤ 16/M^2:= by simpa [beta,abs_of_nonneg hθ0] using hB
    right; refine ⟨Sum.inl 0,?_,?_⟩
    · simp [c,Zx.r]
      constructor
      · linarith only [hθ0]
      · calc θ ≤ 16/M^2:= hθ16
             _ = 8/M^2+8/M^2:= by ring
    · simpa [amp] using G_q1 M θ K hM0 hK hθ0 hθ16 hre
end
end Zw
namespace Z23
open Real Complex Z1q
noncomputable section
lemma real_sq (s:ℝ): ((P s).re)^2=(w s+1)/(2*(w s)^2):= by
  have h1:=P_normSq s
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h1
  have h2:=P_sq_re s
  rw [pow_two,Complex.mul_re] at h2
  have hh: (1/w s+1/(w s)^2)/2=(w s+1)/(2*(w s)^2):= by field_simp [(w_pos s).ne'] <;> ring
  rw [←hh]
  linarith only [h1,h2]
lemma real_le_one (s:ℝ): (P s).re≤ 1:= by
  have h:=P_normSq s
  have h1: 1/w s≤ 1:= (div_le_iff₀ (w_pos s)).mpr (by simpa using w_ge s)
  have hn:‖P s‖≤ 1:= (sq_le_sq₀ (norm_nonneg _) (by norm_num: (0:ℝ)≤ 1)).mp (by simpa using h.le.trans h1)
  exact (Complex.re_le_norm _).trans hn
lemma deficit_ratio (x:ℝ) (hx:1≤ x) (hx2:x^2≤ 2):
    (0.19:ℝ)≤(2*x+1)/(4*x^2*(x+1)):= by
  have hx0:0<x:=by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases h:x≤ 1.3
  · have hs: x^2≤ 1.69:= by nlinarith only [pow_le_pow_left₀ hx0.le h 2]
    have hh: (0.19:ℝ)*4*x^2≤ 1.5:= by linarith
    have hm:=mul_le_mul_of_nonneg_right hh (show 0≤ x+1 by positivity)
    nlinarith only [hm,hx]
  · have hh: (0.19:ℝ)*4*x^2≤ 1.52:= by linarith
    have hm:=mul_le_mul_of_nonneg_right hh (show 0≤ x+1 by positivity)
    nlinarith only [hm,show 1.3≤ x by linarith]
lemma lead_near (s:ℝ) (hs:|s|≤ 1): (P s).re≤ 1-0.19*s^2:= by
  let W:=w s
  let u:ℝ:=(P s).re
  have hW0:0<W:=w_pos s
  have hW1:1≤ W:=w_ge s
  have hW2:W^2=1+s^2:=w_sq s
  have hS:s^2≤ 1:= by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2 |>.trans_eq (by norm_num)
  have hW3:W^2≤ 2:=by linarith
  have hu:u≤ 1:=real_le_one s
  have hU:u^2=(W+1)/(2*W^2):=real_sq s
  have he: 1-u^2=s^2*(2*W+1)/(2*W^2*(W+1)):= by
    rw [hU,show s^2=W^2-1 by linarith only [hW2]]
    field_simp [hW0.ne',show W+1≠0 by linarith]
    ring
  have hr:=deficit_ratio W hW1 hW3
  have hm:=mul_le_mul_of_nonneg_right hr (sq_nonneg s)
  have heq: (2*W+1)/(4*W^2*(W+1))*s^2=(1-u^2)/2:= by rw [he]; field_simp [hW0.ne',show W+1≠0 by linarith] <;> ring
  rw [heq] at hm
  nlinarith only [hm,sq_nonneg (1-u)]
lemma lead_middle (s:ℝ) (hs:1≤|s|): (P s).re≤ 0.81:= by
  let W:=w s
  have hW0:0<W:=w_pos s
  have hW2:W^2=1+s^2:=w_sq s
  have hS:1≤ s^2:= by rw [←sq_abs]; simpa using pow_le_pow_left₀ (by norm_num:(0:ℝ)≤ 1) hs 2
  have hW:1.4≤ W:= by nlinarith only [hW0,hW2,hS]
  have hs1: 1/W≤ 1/1.4:= one_div_le_one_div_of_le (by norm_num) hW
  have hs2: 1/W^2≤ 1/(1.4:ℝ)^2:= one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hW 2)
  have h:=real_sq s
  change ((P s).re)^2=(W+1)/(2*W^2) at h
  have he: (W+1)/(2*W^2)=(1/W+1/W^2)/2:=by field_simp [hW0.ne'] <;> ring
  rw [he] at h
  nlinarith only [h,hs1,hs2]
end
end Z23
namespace Z24
open Real Complex Finset ZMod Zw Zv Zy Zq Z30 Z31 Z1q Z23 Z1t Z2a Z2j Z1s Z13
noncomputable section
lemma coeff_one: coeff 1 (0:ZMod 1) 0=1:= by
  unfold coeff
  have he (j:ZMod 1):stdAddChar ((0:ZMod 1)*j^2-0*j)=1:= by simp
  simp_rw [he]
  simp
lemma middle_theta (M θ:ℝ) (hM:225≤ M) (hθ:0≤ θ) (hs:M^2*θ≤ 4):
    (theta M θ).re≤ scale M*((P (M^2*θ)).re+0.00001):= by
  let s:=M^2*θ
  have hM0:0<M:=by linarith
  have hs0:0≤ s:=by dsimp[s]; positivity
  have hW:w s≤ 4.2:=by
    have h:=w_sq s
    have hs2:=pow_le_pow_left₀ hs0 (show s≤ 4 from hs) 2
    nlinarith only [h,hs2,w_pos s]
  have hl:30≤ lam 1 M s:=Zt.lambda_large_small M (w s) 1 hM (by decide) (w_pos s) (Or.inr ⟨by decide,hW.trans (by norm_num)⟩)
  have hu:IsUnit (0:ZMod 1):=by rw [show (0:ZMod 1)=1 from Subsingleton.elim _ _];exact isUnit_one
  have hsplit:=split_theta 1 M θ 0 hM0 hu
  have hR: (R 1 (0:ZMod 1) M s).re≤ 0.00001:=(Complex.re_le_norm _).trans (residual_tiny 1 0 M s hM0 hu hl)
  have hL:(L 1 (0:ZMod 1) s).re=(P s).re:=by unfold L; rw [coeff_one]; simp
  simp only [Nat.cast_zero,mul_zero,zero_div,zero_add] at hsplit
  rw [hsplit,hL]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hR _) (by unfold scale; positivity)
set_option maxHeartbeats 250000 in
lemma middle_prod (M θ:ℝ) (K:ℕ) (hM:225≤ M) (hK:4*M≤(K:ℝ)) (hθ:0≤ θ) (hS:0.5≤ M^2*θ) (hS':M^2*θ≤ 1):
    ‖∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)‖≤ Real.exp (-0.042*(u M θ)^2):= by
  let s:=M^2*θ
  have hM0:0<M:=by linarith
  have hs0:0≤ s:=by dsimp[s]; positivity
  have hs2:0.25≤ s^2:=by nlinarith only [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤ 0.5) (show 0.5≤ s from hS) 2]
  have hs3:s^2≤ 1:=by simpa using pow_le_pow_left₀ hs0 (show s≤ 1 from hS') 2
  have hP:=lead_near s (by rw [abs_of_nonneg hs0]; exact hS')
  have hT:=middle_theta M θ hM hθ (hS'.trans (by norm_num))
  have hT': (theta M θ).re≤ scale M*(1-0.19*s^2+0.00001):= hT.trans (mul_le_mul_of_nonneg_left (by linarith only [hP]) (by unfold scale; positivity))
  have hgap: (0.19*s^2-0.00001)*(Real.sqrt Real.pi*M)≤ t0 M-(theta M θ).re:=by unfold scale at hT'; linarith only [t0_lower M hM0,hT']
  have hA:0≤ 0.19*s^2-0.00001:=by linarith
  have hg:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sqrtpi_lower hA) hM0.le
  have hnum: 0.042*s^2≤(0.19*s^2-0.00001)*1.772/8-0.00000001:=by linarith only [hs2]
  have hnum':=mul_le_mul_of_nonneg_right hnum hM0.le
  apply (theta_norm_bound M θ K hM0 hK).trans
  apply Real.exp_le_exp.mpr
  rw [u_sq M θ hM0]
  dsimp[s] at *
  nlinarith only [hgap,hg,hnum']
lemma middle_prod2 (M θ:ℝ) (K:ℕ) (hM:225≤ M) (hK:4*M≤(K:ℝ)) (hθ:0≤ θ) (hS:1≤ M^2*θ) (hS':M^2*θ≤ 4):
    ‖∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)‖≤ Real.exp (-0.042*M):= by
  let s:=M^2*θ
  have hM0:0<M:=by linarith
  have hs0:0≤ s:=by dsimp[s]; positivity
  have hP:=lead_middle s (by rw [abs_of_nonneg hs0];exact hS)
  have hT:=middle_theta M θ hM hθ hS'
  have hT': (theta M θ).re≤ scale M*0.81001:=hT.trans (mul_le_mul_of_nonneg_left (by linarith only [hP]) (by unfold scale; positivity))
  exact exp_bound M θ 0.81001 0.042 K hM0 hK (by norm_num) hT' (by norm_num)
end
end Z24
namespace Z2y
open Real Complex Set MeasureTheory Z1t Z2a
open scoped Interval
noncomputable section
set_option maxHeartbeats 250000 in
lemma gaussian_cap (c A a b:ℝ) (hc:0<c) (hA:0<A) (ha:A≤ a) (hab:a≤ b):
    (∫ x in a..b,Real.exp (-c*x^2))≤ Real.exp (-c*A^2)/(2*c*A):= by
  let d:ℝ:= -2*c*A
  have hd:d<0:=by dsimp[d]; nlinarith [mul_pos hc hA]
  have hd0:d≠0:=hd.ne
  have hpt (x:ℝ) (_:x∈Icc a b): Real.exp (-c*x^2)≤ Real.exp (c*A^2)*Real.exp (d*x):= by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp[d]
    nlinarith only [mul_nonneg hc.le (sq_nonneg (x-A))]
  have h1:Continuous (fun x:ℝ=>Real.exp (-c*x^2)):=by fun_prop
  have h2:Continuous (fun x:ℝ=>Real.exp (c*A^2)*Real.exp (d*x)):=by fun_prop
  have h:=intervalIntegral.integral_mono_on hab (show IntervalIntegrable _ volume a b from h1.intervalIntegrable _ _) (show IntervalIntegrable _ volume a b from h2.intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left Real.exp hd0,smul_eq_mul,integral_exp] at h
  have hda:d*a≤ d*A:=mul_le_mul_of_nonpos_left ha hd.le
  have hExp:=Real.exp_le_exp.mpr hda
  have hT: d⁻¹*(Real.exp (d*b)-Real.exp (d*a))≤(-d)⁻¹*Real.exp (d*A):= by
    have hneg: d⁻¹≤ 0:=inv_nonpos.mpr hd.le
    have hh:=mul_le_mul_of_nonpos_left (show -Real.exp (d*a)≤ Real.exp (d*b)-Real.exp (d*a) by linarith [Real.exp_nonneg (d*b)]) hneg
    have hh': d⁻¹*(-Real.exp (d*a))=(-d)⁻¹*Real.exp (d*a):=by rw [inv_neg];ring
    rw [hh'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hExp (inv_nonneg.mpr (neg_nonneg.mpr hd.le)))
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hT (Real.exp_nonneg _)).trans_eq
  rw [mul_comm ((-d)⁻¹),←mul_assoc,←Real.exp_add]
  have he:c*A^2+d*A= -c*A^2:=by dsimp[d];ring
  rw [he]
  have he2:-d=2*c*A:=by dsimp[d];ring
  rw [he2,div_eq_mul_inv]
set_option maxHeartbeats 250000 in
lemma normalized_gauss (M k c A a b:ℝ) (K:ℕ) (hM:0<M) (hk:0≤ k) (hc:0<c) (hA:0<A)
    (ha:0≤ a) (hab:a≤ b) (hAs:A≤ a*sc M)
    (hpt:∀ θ∈Icc a b,‖G M K θ‖≤ k/M^2*Real.exp (-c*(u M θ)^2)):
    2*(M^2*sc M)*(∫ θ in a..b,‖G M K θ‖)≤ 2*k*Real.exp (-c*A^2)/(2*c*A):= by
  have hs:=sc_pos M hM
  have hcont:Continuous (fun θ:ℝ=>k/M^2*Real.exp (-c*(θ*sc M)^2)):=by fun_prop
  have h:=intervalIntegral.integral_mono_on hab (show IntervalIntegrable _ volume a b from (G_norm_cont M K).intervalIntegrable _ _) (show IntervalIntegrable _ volume a b from hcont.intervalIntegrable _ _) (fun θ hθ=>by
    have hu:u M θ=θ*sc M:=by unfold u; rw [abs_of_nonneg (ha.trans hθ.1)]
    simpa only [hu] using hpt θ hθ)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_right (fun x:ℝ=>Real.exp (-c*x^2)) hs.ne',smul_eq_mul] at h
  have h2:=gaussian_cap c A (a*sc M) (b*sc M) hc hA hAs (mul_le_mul_of_nonneg_right hab hs.le)
  have h3:=mul_le_mul_of_nonneg_left h2 (show 0≤ k/M^2*(sc M)⁻¹ by positivity)
  have h4:=mul_le_mul_of_nonneg_left h (show 0≤ 2*(M^2*sc M) by positivity)
  have he:2*(M^2*sc M)*(k/M^2*((sc M)⁻¹*∫ x in a*sc M..b*sc M,Real.exp (-c*x^2)))=2*k*(∫ x in a*sc M..b*sc M,Real.exp (-c*x^2)):=by field_simp [hM.ne',hs.ne'] <;> ring
  rw [he] at h4
  have hh:=mul_le_mul_of_nonneg_left h2 (show 0≤ 2*k by positivity)
  exact h4.trans (by convert hh using 1 <;> ring)
end
end Z2y
namespace Zz
def eup (m:Nat) (r:Rat): Rat:= (368/1000:Rat)^m/(1+r/16)^16
def t1: Rat:= (5/2)*eup 1 (70275/100000)/(2*(139/1000)*(7/2))
def t2: Rat:= 3*eup 1 (4625/10000)/(2*(104/1000)*(15/4))
def t3: Rat:= 4*(1001/1000)*eup 2 (3625/10000)/(2*(42/1000)*(15/2))
def t4: Rat:= 30*(1001/1000)*15*eup 9 (45/100)
def t5: Rat:= 4*(22/7)*225^4*15*eup 30 (15/100)
def t6: Rat:= 128*225^2*15*eup 19 (8675/10000)
def t7: Rat:= 16368*225^2*15*eup 24 (8625/10000)
def t8: Rat:= 544*15*eup 19 (935/1000)
def t9: Rat:= 320*225^2*15*eup 20 (925/1000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem total: t1+t2+t3+t4+t5+t6+t7+t8+t9 < (270/100:Rat):= by decide +kernel
end Zz
namespace Zu
open Real Z26 Zz
noncomputable section
lemma exp_upper_residual (m:ℕ) (r:Rat) (hr:0≤(r:ℝ)):
    Real.exp (-((m:ℝ)+(r:ℝ)))≤(eup m r:ℝ):= by
  have h1: Real.exp (-(m:ℝ))≤(0.368:ℝ)^m:= by
    rw [show -(m:ℝ)=(m:ℝ)*(-1) by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_one_upper m
  have hh: 1+(r:ℝ)/16≤ Real.exp ((r:ℝ)/16):= by linarith [Real.add_one_le_exp ((r:ℝ)/16)]
  have hpow:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤ 1+(r:ℝ)/16) hh 16
  rw [←Real.exp_nat_mul,show ((16:ℕ):ℝ)*((r:ℝ)/16)=r by push_cast; ring] at hpow
  have h2:Real.exp (-(r:ℝ))≤ 1/(1+(r:ℝ)/16)^16:= by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow
  rw [neg_add,Real.exp_add]
  unfold eup
  push_cast
  have hm:=mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity:(0:ℝ)≤ 0.368^m)
  simpa only [show (368/1000:ℝ)=0.368 by norm_num,div_eq_mul_inv,one_mul] using hm
set_option maxHeartbeats 500000 in
lemma pow_exp_mono (M M0 c:ℝ) (n:ℕ) (h0:0<M0) (hM:M0≤ M) (hc:(n:ℝ)≤ c*M0):
    M^n*Real.exp (-c*M)≤ M0^n*Real.exp (-c*M0):= by
  let x:ℝ:= (M-M0)/M0
  have hx:0≤ x:=by dsimp[x]; exact div_nonneg (sub_nonneg.mpr hM) h0.le
  have h1:M/M0≤ Real.exp x:= by
    have he:M/M0=1+x:= by dsimp[x]; field_simp [h0.ne']; ring
    rw [he]
    linarith [Real.add_one_le_exp x]
  have hh:=pow_le_pow_left₀ (div_nonneg (h0.le.trans hM) h0.le) h1 n
  rw [←Real.exp_nat_mul,div_pow] at hh
  have h2:(n:ℝ)*x≤ c*(M-M0):= by
    dsimp[x]
    have hmul:=mul_le_mul_of_nonneg_right hc (show 0≤(M-M0)/M0 by exact div_nonneg (sub_nonneg.mpr hM) h0.le)
    calc
      (n:ℝ)*((M-M0)/M0) ≤ c*M0*((M-M0)/M0):= hmul
      _ = c*(M-M0):= by field_simp [h0.ne']
  have h3:=hh.trans (Real.exp_le_exp.mpr h2)
  have h4:= (div_le_iff₀ (pow_pos h0 n)).mp h3
  have h5:=mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg (-c*M))
  rw [mul_comm (Real.exp (c*(M-M0))) (M0^n),mul_assoc,←Real.exp_add,show c*(M-M0)+ -c*M=-c*M0 by ring] at h5
  exact h5
lemma sqrt_pow_exp_mono (M M0 c:ℝ) (n:ℕ) (h0:0<M0) (hM:M0≤ M) (hc:((n+1:ℕ):ℝ)≤ c*M0):
    M^n*Real.sqrt M*Real.exp (-c*M)≤ M0^n*Real.sqrt M0*Real.exp (-c*M0):= by
  have hM0:=h0.trans_le hM
  have hs0: 0<Real.sqrt M0:=Real.sqrt_pos.mpr h0
  have hsM: 0<Real.sqrt M:=Real.sqrt_pos.mpr hM0
  have hS: Real.sqrt M/Real.sqrt M0≤ M/M0:= by
    have hratio: 1≤ Real.sqrt M/Real.sqrt M0:= (le_div_iff₀ hs0).mpr (by simpa using Real.sqrt_le_sqrt hM)
    have he: (Real.sqrt M/Real.sqrt M0)^2=M/M0:= by rw [div_pow,Real.sq_sqrt hM0.le,Real.sq_sqrt h0.le]
    rw [←he]
    nlinarith [mul_nonneg (show 0≤ Real.sqrt M/Real.sqrt M0 by positivity) (sub_nonneg.mpr hratio)]
  have hS':= (div_le_div_iff₀ hs0 h0).mp hS
  have hp:=pow_exp_mono M M0 c (n+1) h0 hM hc
  have hS'':= mul_le_mul_of_nonneg_left hS' (show 0≤ M^n*Real.exp (-c*M) by positivity)
  have hp':= mul_le_mul_of_nonneg_right hp hs0.le
  apply (mul_le_mul_iff_right₀ h0).mp
  rw [pow_succ,pow_succ] at hp'
  nlinarith only [hS'',hp']
end
end Zu
namespace Z1o
open Real Zu Zz
noncomputable section
lemma bound225 (M c z:ℝ) (n m:ℕ) (r:Rat) (hM:225≤ M) (hz:0≤ z) (hr:0≤(r:ℝ))
    (hcn:((n+1:ℕ):ℝ)≤ c*225) (heq:225*c=(m:ℝ)+(r:ℝ)):
    z*M^n*Real.sqrt M*Real.exp (-c*M)≤ z*225^n*15*(eup m r:ℝ):= by
  have h:=sqrt_pow_exp_mono M 225 c n (by norm_num) hM hcn
  rw [show Real.sqrt (225:ℝ)=15 by norm_num] at h
  have he:Real.exp (-c*225)≤(eup m r:ℝ):=by
    have hh:=exp_upper_residual m r hr
    rwa [show -((m:ℝ)+(r:ℝ))=-c*225 by linarith only [heq]] at hh
  have hmul:=mul_le_mul_of_nonneg_left he (show 0≤(225:ℝ)^n*15 by positivity)
  have htotal:=mul_le_mul_of_nonneg_left (h.trans hmul) hz
  simpa only [mul_assoc] using htotal
lemma t1_le: (2.5:ℝ)*Real.exp (-0.139*3.5^2)/(2*0.139*3.5)≤(t1:ℝ):= by
  have hh:=exp_upper_residual 1 (70275/100000) (by norm_num)
  have he:Real.exp (-0.139*3.5^2)≤(eup 1 (70275/100000):ℝ):=by convert hh using 1 <;> norm_num
  unfold t1; push_cast
  have he0:0≤(eup 1 (70275/100000):ℝ):=(Real.exp_nonneg _).trans he
  gcongr <;> first | positivity | norm_num
lemma t2_le: (3:ℝ)*Real.exp (-0.104*3.75^2)/(2*0.104*3.75)≤(t2:ℝ):= by
  have hh:=exp_upper_residual 1 (4625/10000) (by norm_num)
  have he:Real.exp (-0.104*3.75^2)≤(eup 1 (4625/10000):ℝ):=by convert hh using 1 <;> norm_num
  unfold t2; push_cast
  have he0:0≤(eup 1 (4625/10000):ℝ):=(Real.exp_nonneg _).trans he
  gcongr <;> first | positivity | norm_num
lemma t3_le: (4:ℝ)*Real.exp (-0.042*7.5^2)/(2*0.042*7.5)≤(t3:ℝ):= by
  have hh:=exp_upper_residual 2 (3625/10000) (by norm_num)
  have he:Real.exp (-0.042*7.5^2)≤(eup 2 (3625/10000):ℝ):=by convert hh using 1 <;> norm_num
  unfold t3; push_cast
  have he0:0≤(eup 2 (3625/10000):ℝ):=(Real.exp_nonneg _).trans he
  gcongr <;> norm_num
lemma t4_le (M:ℝ) (hM:225≤ M): 30*Real.sqrt M*Real.exp (-0.042*M)≤(t4:ℝ):= by
  have h:=bound225 M 0.042 30 0 9 (45/100) hM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold t4; push_cast
  norm_num only [pow_zero,mul_one] at h
  have he:0≤(eup 9 (45/100):ℝ):=by unfold eup; positivity
  have h': 30*Real.sqrt M*Real.exp (-0.042*M)≤450*(eup 9 (45/100):ℝ):= by
    convert h using 1 <;> norm_num
  apply h'.trans
  nlinarith only [he]
lemma t5_le (M:ℝ) (hM:225≤ M): 4*Real.pi*M^4*Real.sqrt M*Real.exp (-0.134*M)≤(t5:ℝ):= by
  have hM0:0<M:=by linarith
  have hpi:Real.pi≤ 22/7:=(show Real.pi<22/7 by exact Real.pi_lt_d20.trans (by norm_num)).le
  have h:=bound225 M 0.134 (4*(22/7)) 4 30 (15/100) hM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by norm_num)) (by positivity:M^4≥ 0)) (Real.sqrt_nonneg M)) (Real.exp_nonneg _)).trans ?_
  unfold t5; push_cast; exact h
lemma t6_le (M:ℝ) (hM:225≤ M): 128*M^2*Real.sqrt M*Real.exp (-0.0883*M)≤(t6:ℝ):= by
  have h:=bound225 M 0.0883 128 2 19 (8675/10000) hM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold t6; push_cast; exact h
lemma t7_le (M:ℝ) (hM:225≤ M): 16368*M^2*Real.sqrt M*Real.exp (-0.1105*M)≤(t7:ℝ):= by
  have h:=bound225 M 0.1105 16368 2 24 (8625/10000) hM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold t7; push_cast; exact h
lemma t8_le (M:ℝ) (hM:225≤ M): 544*Real.sqrt M*Real.exp (-0.0886*M)≤(t8:ℝ):= by
  have h:=bound225 M 0.0886 544 0 19 (935/1000) hM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold t8; push_cast; simpa only [pow_zero,mul_one] using h
lemma t9_le (M:ℝ) (hM:225≤ M): 320*M^2*Real.sqrt M*Real.exp (-0.093*M)≤(t9:ℝ):= by
  have h:=bound225 M 0.093 320 2 20 (925/1000) hM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold t9; push_cast; exact h
lemma total_real: (t1:ℝ)+t2+t3+t4+t5+t6+t7+t8+t9<2.70:= by
  have hh: (((t1+t2+t3+t4+t5+t6+t7+t8+t9):Rat):ℝ)<((270/100:Rat):ℝ):= Rat.cast_lt.mpr total
  push_cast at hh
  convert hh using 1 <;> norm_num
end
end Z1o
namespace Z1p
open Real Complex Set MeasureTheory Z29 Z24 Z2y Z1o Zz Z1t Z2a
open scoped Interval
noncomputable section
set_option maxHeartbeats 250000 in
lemma tail (M:ℝ) (K:ℕ) (hM:225≤ M) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 3.5/sc M..Real.pi,‖G M K θ‖)≤ 1.35:= by
  have hM0:0<M:=by linarith
  have hsc:=sc_pos M hM0
  have hS: 15≤ Real.sqrt M:= by rw [←show Real.sqrt (225:ℝ)=15 by norm_num];exact Real.sqrt_le_sqrt hM
  let a:ℝ:=3.5/sc M
  let b:ℝ:=1/(4*M^2)
  let c:ℝ:=1/(2*M^2)
  let d:ℝ:=1/M^2
  let e:ℝ:=4/M^2
  have ha:0≤ a:=by dsimp[a];positivity
  have hb:0≤ b:=by dsimp[b];positivity
  have hc:0≤ c:=by dsimp[c];positivity
  have hd:0≤ d:=by dsimp[d];positivity
  have he:0≤ e:=by dsimp[e];positivity
  have haS:a*sc M=3.5:=by dsimp[a];field_simp [hsc.ne']
  have hbS:b*sc M=Real.sqrt M/4:=by dsimp[b,sc];field_simp [hM0.ne'] <;> ring
  have hcS:c*sc M=Real.sqrt M/2:=by dsimp[c,sc];field_simp [hM0.ne'] <;> ring
  have hab:a≤ b:=by apply (mul_le_mul_iff_right₀ hsc).mp; rw [mul_comm (sc M) a,mul_comm (sc M) b,haS,hbS];linarith
  have hbc:b≤ c:=by dsimp[b,c];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith [sq_nonneg M]
  have hcd:c≤ d:=by dsimp[c,d];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith [sq_nonneg M]
  have hde:d≤ e:=by dsimp[d,e];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith [sq_nonneg M]
  have heπ:e≤ Real.pi:=by
    dsimp[e]
    have h2:(225:ℝ)^2≤ M^2:=pow_le_pow_left₀ (by norm_num) hM 2
    apply (div_le_iff₀ (by positivity)).mpr
    have hh:=mul_le_mul_of_nonneg_right (show (3:ℝ)≤ Real.pi by linarith [Real.pi_gt_three]) (sq_nonneg M)
    nlinarith only [h2,hh]
  have hθle (x z:ℝ) (h:x≤ z/M^2): x*M^2≤ z:= (le_div_iff₀ (by positivity)).mp h
  have hθge (x z:ℝ) (h:z/M^2≤ x): z≤ x*M^2:= (div_le_iff₀ (by positivity)).mp h
  have h1:=normalized_gauss M 1.25 0.139 3.5 a b K hM0 (by norm_num) (by norm_num) (by norm_num) ha hab haS.ge (by
    intro θ hθ
    have hθb:θ≤(1/4)/M^2:=hθ.2.trans_eq (by dsimp[b];field_simp [hM0.ne'])
    exact near1 M θ K hM hK (ha.trans hθ.1) (hθle θ (1/4) hθb))
  have h2:=normalized_gauss M 1.5 0.104 3.75 b c K hM0 (by norm_num) (by norm_num) (by norm_num) hb hbc (by rw [hbS];linarith) (by
    intro θ hθ
    have hθc:θ≤(1/2)/M^2:=hθ.2.trans_eq (by dsimp[c];field_simp [hM0.ne'])
    exact near2 M θ K hM hK (hb.trans hθ.1) (hθle θ (1/2) hθc))
  have h3:=normalized_gauss M 2 0.042 7.5 c d K hM0 (by norm_num) (by norm_num) (by norm_num) hc hcd (by rw [hcS];linarith) (by
    intro θ hθ
    have hs1:0.5≤ M^2*θ:=by rw [mul_comm];apply hθge;exact (by dsimp[c];field_simp [hM0.ne'] <;> norm_num: (0.5:ℝ)/M^2=c) ▸ hθ.1
    have hs2:M^2*θ≤ 1:=by rw [mul_comm];exact hθle θ 1 hθ.2
    have hθ0:=hc.trans hθ.1
    have hf:=factor_norm M θ hM0
    rw [abs_of_nonneg hθ0] at hf
    have hf':‖factor M θ‖≤ 2/M^2:=by
      calc
        ‖factor M θ‖ ≤ 1/M^2+θ:= hf
        _ ≤ 1/M^2+1/M^2:= add_le_add_right hθ.2 _
        _ = 2/M^2:= by ring
    unfold G
    change ‖factor M θ* _‖≤ _
    rw [norm_mul]
    exact mul_le_mul hf' (middle_prod M θ K hM hK hθ0 hs1 hs2) (norm_nonneg _) (by positivity))
  have hpt4: ∀ θ∈Icc d e,‖G M K θ‖≤ 5/M^2*Real.exp (-0.042*M):=by
    intro θ hθ
    have hs1:1≤ M^2*θ:=by rw [mul_comm];exact hθge θ 1 hθ.1
    have hs2:M^2*θ≤ 4:=by rw [mul_comm];exact hθle θ 4 hθ.2
    have hθ0:=hd.trans hθ.1
    have hf:=factor_norm M θ hM0
    rw [abs_of_nonneg hθ0] at hf
    have hf':‖factor M θ‖≤ 5/M^2:=by
      calc
        ‖factor M θ‖ ≤ 1/M^2+θ:= hf
        _ ≤ 1/M^2+4/M^2:= add_le_add_right hθ.2 _
        _ = 5/M^2:= by ring
    unfold G
    change ‖factor M θ* _‖≤ _
    rw [norm_mul]
    exact mul_le_mul hf' (middle_prod2 M θ K hM hK hθ0 hs1 hs2) (norm_nonneg _) (by positivity)
  have h4:=intervalIntegral.integral_mono_on hde ((G_norm_cont M K).intervalIntegrable _ _) (show IntervalIntegrable _ volume d e from continuous_const.intervalIntegrable _ _) hpt4
  rw [intervalIntegral.integral_const,smul_eq_mul] at h4
  have h4':2*(M^2*sc M)*(∫ θ in d..e,‖G M K θ‖)≤ 30*Real.sqrt M*Real.exp (-0.042*M):=by
    have hh:=mul_le_mul_of_nonneg_left h4 (show 0≤ 2*(M^2*sc M) by positivity)
    apply hh.trans_eq
    dsimp[d,e,sc]
    field_simp [hM0.ne'] <;> ring
  have hf:=Zx.raw_bound M K hM0 heπ (Zw.cover M K hM hK)
  have h1':= h1.trans (show 2*1.25*Real.exp (-0.139*3.5^2)/(2*0.139*3.5)≤(t1:ℝ) by rw [show (2*1.25:ℝ)=2.5 by norm_num];exact t1_le)
  have h2':= h2.trans (show 2*1.5*Real.exp (-0.104*3.75^2)/(2*0.104*3.75)≤(t2:ℝ) by rw [show (2*1.5:ℝ)=3 by norm_num];exact t2_le)
  have h3':= h3.trans (show 2*2*Real.exp (-0.042*7.5^2)/(2*0.042*7.5)≤(t3:ℝ) by rw [show (2*2:ℝ)=4 by norm_num];exact t3_le)
  have h4'':= h4'.trans (t4_le M hM)
  have hf': 2*(M^2*sc M)*(∫ θ in e..Real.pi,‖G M K θ‖)≤(t5:ℝ)+t6+t7+t8+t9:= by
    exact hf.trans (by linarith only [t5_le M hM,t6_le M hM,t7_le M hM,t8_le M hM,t9_le M hM])
  have hi (x y:ℝ):IntervalIntegrable (fun θ=>‖G M K θ‖) volume x y:= (G_norm_cont M K).intervalIntegrable _ _
  have hsum: (∫ θ in a..Real.pi,‖G M K θ‖)=(∫ θ in a..b,‖G M K θ‖)+(∫ θ in b..c,‖G M K θ‖)+(∫ θ in c..d,‖G M K θ‖)+(∫ θ in d..e,‖G M K θ‖)+(∫ θ in e..Real.pi,‖G M K θ‖):= by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c),intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c d),intervalIntegral.integral_add_adjacent_intervals (hi a d) (hi d e),intervalIntegral.integral_add_adjacent_intervals (hi a e) (hi e Real.pi)]
  change (M^2*sc M)*(∫ θ in a..Real.pi,‖G M K θ‖)≤ 1.35
  rw [hsum]
  nlinarith only [h1',h2',h3',h4'',hf',total_real]
end
end Z1p
namespace Z2u
open Z2r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76:Nat:= 0xffcb5600ffc9c800ffc34900ffb7d800ffa77600ff922500ff77e300ff58b400ff349700ff0b8f00fedd9c00feaac200fe730100fe365c00fdf4d500fdae6f00fd632d00fd131100fcbe1e00fc645900fc05c400fba26300fb3a3a00facd4e00fa5ba100f9e53900f96a1b00f8ea4a00f865cd00f7dca700f74edf00f6bc7a00f6257e00f589f100f4e9d700f4453900f39c1c00f2ee8600f23c7f00f1860d00f0cb3800f00c0600ef487f00ee80ab00edb49200ece43a00ec0fad00eb36f200ea5a1300e9791600e8940600e7aaec00e6bdcf00e5ccb900e4d7b400e3deca00e2e20200e1e16900e0dd0700dfd4e600dec91100ddb99200dca67400db8fc100da758300d957c700d8369700d711fe00d5ea0700d4bebf00d3902f00d25e6500d1296c00cff15000ceb61d00cd77df00cc36a200caf27400c9ab6000c8617300c714b900c5c54100c4731600c31e4600c1c6dd00c06cea00bf107a00bdb19900bc505600baecbe00b986df00b81ec700b6b48300b5482200b3d9b200b2694100b0f6dc00af829400ae0c7500ac948e00ab1aee00a99fa400a822bd00a6a44900a5245700a3a2f500a2203200a09c1d009f16c5009d903a009c088a009a7fc40098f5f700976b340095df88009453040092c5b6009137ae008fa8fb008e19ad008c89d2008af97c008968b80087d797008646270084b4790083229c0081909f007ffe93007e6c85007cda87007b48a70079b6f500782580007694590075038e0073732e0071e34b007053f2006ec533006d371e006ba9c1006a1d2d006891710067069c00657cbc0063f3e200626c1c0060e57a005f600b005ddbdd005c5900005ad782005957730057d8e100565bdc0054e070005366af0051eea500507861004f03f3004d9167004c20ce004ab233004945a70047db37004672f100450ce20043a919004247a40040e88f003f8bea003e31c0003cda1f003b8515003a32af0038e2f90037960100364bd40035047e0033c00c00327e8b003140060030048b002ecc25002d96e0002c64c8002b35ea002a0a500028e2070027bd1900269b9300257d7e002462e700234bd80022385c0021287e00201c47001f13c3001e0efb001d0dfa001c10ca001b1773001a22010019307c001842ed0017595f001673d9001592650014b50b0013dbd5001306c9001235f1001169550010a0fc000fdcee000f1d33000e61d2000daad2000cf83b000c4a13000ba061000afb2c000a5a790009be50000926b6000893b00008054600077b7b0006f656000675dc0005fa11000582fa0005109c0004a2fc00043a1d0003d603000376b400031c310002c67e000275a0000229990001e26c0001a01b000162a900012a1a0000f66e0000c7a800009dc9000078d4000058c900003daa0000277800001634000009de0000027700000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sines_check: (List.range 257).all (fun j=>get 32 z76 j==sinCalc j)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8a:Nat:= 0x2b7c57b02b5c65702b3c8f502b1cd5002afd36902addb3602abe4ba02a9eff502a7fce602a60b8502a41bd702a22dd902a04187029e56df029c6de3029a868e0298a0e00296bcd50294da6f0292f9aa02911a85028f3cfe028d6113028b86c40289ae120287d6f10286016b02842d7602825b1902808a48027ebb0a027ced59027b21370279569c02778d8e0275c6080274000702723b8b02707893026eb71e026cf729026b38b102697bb90267c03b0266063902644daf0262969e0260e100025f2cd9025d7a23025bc8e0025a190d02586aa90256bdb002551224025368030251bf4d025017fa024e7210024ccd88024b2a67024988a60247e845024649440244aba202430f550241746b023fdad8023e429d023cabb9023b162a023981f00237ef0702365d720234cd2902333e330231b08902302429022e9916022d0f4d022b86cc0229ff910228799b0226f4eb0225717d0223ef5002226e640220eeb7021f704b021df318021c7721021afc64021982e202180a950216937f02151da00213a8f40212357a0210c333020f521a020de233020c7378020b05e90209998802082e4f0206c44102055b590203f39802028cff0201278801ffc33601fe600501fcfdf501fb9d0501fa3d3101f8de8001f780e701f6246b01f4c90a01f36ec101f2159201f0bd7501ef667101ee108001ecbba401eb67da01ea152001e8c37901e772e001e6235201e4d4d401e3876001e23afa01e0ef9b01dfa54501de5bf601dd13b101dbcc6d01da863001d940f701d7fcc001d6b98a01d5775401d4361f01d2f5e701d1b6ac01d0786c01cf3b2801cdfee101ccc39101cb893a01ca4fd901c9177001c7dffc01c6a97c01c573f001c43f5601c30bad01c1d8f601c0a72c01bf765401be466601bd176601bbe95301babc2901b98fe901b8649401b73a2501b6109e01b4e7fd01b3c03f01b2996901b1737501b04e6401af2a3201ae06e201ace47401abc2e201aaa23101a9825b01a8636201a7454301a627ff01a50b9701a3f00601a2d54b01a1bb6a01a0a25d019f8a27019e72c5019d5c35019c4679019b3191019a1d7601990a2f0197f7b60196e60b0195d52e0194c51e0193b5da0192a762019199b401908cd1018f80b6018e7562018d6ad5018c6112018b5812018a4fd701894860018841ad01873bbd0186368f0185322201842e7201832b8401822956018127e501802730017f273a017e27ff017d297d017c2bb7017b2eab017a3257017936bb01783bd5017741a70176482f01754f6b0174575c01736000017269590171736301707e1e016f8989016e95a6016da272016cafec016bbe15016acced0169dc6e0168ec9d0167fd7601670efb0166212a016534000164478101635bab01627079016185f101609c0a015fb2cc015eca33015de23d015cfaea015c143c015b2e2b015a48bf015963f301587fc801579c3b0156b94d0155d6fe0154f54d01541438015333be015253e2015174a1015095f9014fb7ec014eda79014dfd9e014d215b014c45ae014b6a9a014a901b0149b6320148dcde0148042001472bf60146545b01457d560144a6e40143d1040142fbb1014226f3014152c201407f24013fac0f013ed98d013e0797013d362f013c6550013b9501013ac53d0139f602013927530138592d01378b900136be7c0135f1f0013525ec01345a6f01338f790132c5090131fb1c013131b7013068d7012fa077012ed89e012e1148012d4a74012c8421012bbe4f012af900012a343001296fe00128ac0f0127e8be012725ec012663950125a1bd0124e06201241f8501235f2301229f3a0121dfcf012120e001206265011fa469011ee6e5011e29d8011d6d45011cb128011bf584011b3a56011a7f9e0119c55c01190b8f01185238011799540116e0e6011628eb011571630114ba4e011403ac01134d7a011297bb0111e26901112d8c0110791d010fc521010f118f010e5e6f010dabbc010cf978010c47a1010b9637010ae53c010a34ab010984850108d4cc0108257f0107769c0106c82101061a1001056c6a0104bf2e01041258010365ed0102b9e701020e4a010163130100b84401000ddb00ff63d800feba3900fe110000fd682b00fcbfbb00fc17af00fb700800fac8c100fa21e000f97b5f00f8d54000f82f8300f78a2900f6e52e00f6409400f59c5900f4f88100f4550600f3b1ed00f30f2f00f26cd100f1cad100f1292f00f087ea00efe70300ef467600eea64700ee067500ed66fc00ecc7e100ec292000eb8ab900eaecae00ea4efa00e9b1a000e914a100e877fb00e7dbad00e73fb600e6a41800e608d200e56de300e4d34800e4390900e39f1d00e3058700e26c4700e1d35c00e13ac700e0a28700e00a9a00df730100dedbbd00de44cb00ddae2e00dd17e200dc81e900dbec4300db56ee00dac1ec00da2d3b00d998d900d904ca00d8710a00d7dd9a00d74a7c00d6b7ac00d6252a00d592fa00d5011700d46f8200d3de3c00d34d4400d2bc9700d22c3a00d19c2900d10c6500d07ced00cfedc100cf5ee100ced04e00ce420500cdb40600cd265600cc98ec00cc0bce00cb7efa00caf26f00ca662e00c9da3600c94e8600c8c32100c8380300c7ad2d00c7229e00c6985700c60e5900c584a100c4fb3000c4720400c3e92100c3608200c2d82a00c2501800c1c84b00c140c200c0b97e00c0328000bfabc500bf254f00be9f1c00be192e00bd938300bd0e1b00bc88f500bc041300bb7f7300bafb1500ba76f800b9f31d00b96f8600b8ec2d00b8691700b7e64200b763ae00b6e15800b65f4300b5dd6f00b55bdc00b4da8600b4597000b3d89800b3580200b2d7a700b2578c00b1d7b000b1581100b0d8ae00b0598b00afdaa400af5bfd00aedd9100ae5f6000ade16c00ad63b800ace63b00ac68fd00abebf900ab6f3200aaf2a500aa765400a9fa3c00a97e6200a902be00a8875700a80c2900a7913800a7167d00a69bfd00a621b600a5a7a900a52dd400a4b43700a43ad200a3c1a600a348b400a2cff900a2577400a1df2a00a1671300a0ef3400a0778e00a0001e009f88e4009f11e2009e9b16009e247f009dae1f009d37f3009cc1fe009c4c3e009bd6b4009b615d009aec3c009a7751009a029800998e15009919c50098a5aa009831c20097be0e00974a8f0096d740009664260095f13e00957e8b00950c09009499ba0094279c0093b5b2009343fa0092d2700092611c0091eff900917f0500910e4400909db300902d53008fbd23008f4d26008edd58008e6dbb008dfe4d008d8f0f008d2000008cb121008c4274008bd3f2008b65a1008af77f008a898e008a1bca0089ae33008940cc0088d393008866880087f9ab00878cfb0087207c0086b427008648000085dc080085703b0085049d0084992a00842de40083c2cb008357de0082ed1e00828289008218210081ade4008143d40080d9ef00807036008006a6007f9d44007f340a007ecafe007e621a007df963007d90d6007d2873007cc039007c582b007bf046007b888c007b20fa007ab992007a52540079eb3f0079845400791d910078b6f90078508a0077ea400077842000771e2a0076b85b007652b50075ed37007587e2007522b30074bdae007458ce0073f41700738f8800732b1e0072c6de007262c40071fed000719b020071375c0070d3de0070708500700d52006faa46006f4761006ee4a2006e8207006e1f92006dbd44006d5b1c006cf918006c9739006c3581006bd3ee006b727e006b1135006ab00f006a4f100069ee3300698d7d00692cea0068cc7b00686c3100680c0a0067ac0900674c2a0066ec6f00668cda00662d650065ce1500656ee800650fdf0064b0f9006452360063f39600639519006336be0062d88800627a7100621c7f0061bead006160ff006103740060a60a006048c2005feb9d005f8e97005f31b5005ed4f4005e7855005e1bd7005dbf79005d633f005d0725005cab2b005c4f53005bf39d005b9805005b3c8f005ae13a005a8605005a2af10059cffc0059752800591a740058bfe10058656d00580b190057b0e4005756d10056fcdc0056a308005649520055efbb0055964300553cec0054e3b400548a9a0054319f0053d8c200538006005327680052cee70052768500521e430051c61f00516e19005116300050be68005066bc00500f2d004fb7be004f606a004f0937004eb21f004e5b26004e044a004dad8d004d56eb004d0068004caa02004c53b9004bfd8b004ba77d004b5189004afbb5004aa5fc004a50600049fae00049a57d004950360048fb0b0048a5fe0048510b0047fc360047a77c004752de0046fe5c0046a9f5004655ac0046017d0045ad6a00455973004505980044b1d600445e3400440aa70043b738004363e7004310ad0042bd9200426a8e004217a70041c4dc0041722900411f930040cd1500407ab40040286c003fd63f003f842c003f3233003ee055003e8e90003e3ce7003deb56003d99e1003d4884003cf741003ca61a003c550b003c0414003bb339003b6278003b11cd003ac13e003a70c9003a206d0039d02700397ffd00392feb0038dff3003890130038404d0037f09e0037a10a0037518f0037022b0036b2df003663ad003614930035c591003576a9003527d80034d91d00348a7d00343bf40033ed8400339f2c003350eb003302c40032b4b3003266ba003218d90031cb0e00317d5d00312fc10030e23f003094d400304780002ffa43002fad1d002f600e002f1318002ec637002e7970002e2cbc002de022002d939f002d4730002cfad9002cae9a002c6270002c165e002bca63002b7e7e002b32af002ae6f6002a9b54002a4fc9002a04530029b8f500296dab002922770028d75b00288c55002841630027f6890027abc3002761140027167b0026cbf7002681890026372f0025ecee0025a2c0002558a800250ea40024c4b700247ae00024311d0023e76f00239dd80023545500230ae60022c18d0022784a00222f1b0021e60100219cfb0021540a00210b2e0020c268002079b500203117001fe890001fa019001f57ba001f0f6e001ec736001e7f14001e3706001def0b001da725001d5f54001d1795001ccfeb001c8855001c40d4001bf966001bb20d001b6ac7001b2394001adc75001a956b001a4e74001a07910019c0c100197a050019335d0018ecc70018a64400185fd70018197c0017d33400178d00001746df001700d10016bad6001674ee00162f1a0015e9580015a3aa00155e0e001518850014d30f00148dac0014485c0014031f0013bdf4001378dc001333d60012eee40012aa03001265350012207a0011dbd00011973a001152b600110e440010c9e5001085980010415c000ffd33000fb91c000f7518000f3125000eed44000ea975000e65b8000e220d000dde75000d9aee000d5778000d1414000cd0c2000c8d81000c4a54000c0736000bc42b000b8131000b3e49000afb73000ab8ac000a75f8000a33560009f0c40009ae4400096bd6000929790008e72c0008a4f1000862c7000820ae0007dea600079caf00075ac9000718f40006d7300006957c000653da000612490005d0c800058f5700054df800050ca90004cb6b00048a3e00044921000408150003c7190003862e00034553000304890002c3ce000283250002428b000202020001c18900018121000140c8000100800000c048000080200000400800000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hlog_check: (List.range 1025).all (fun j=>get 32 z8a j==hCalc j)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w64:Nat:= 0x700000008000000090000000a0000000c0000000d0000000f000000110000001400000016000000190000001c0000002000000024000000290000002e000000340000003a000000420000004a000000530000005d00000068000000750000008300000093000000a4000000b8000000ce000000e6000001010000011f00000140000001650000018e000001bc000001ee0000022600000264000002a9000002f500000349000003a60000040d0000047e000004fc000005860000061e000006c60000077f0000084b0000092b00000a2100000b3000000c5a00000da100000f0800001091000012410000141a000016210000185800001ac500001d6c000020520000237d000026f300002ab900002ed7000033550000383900003d8e0000435b000049aa00005087000057fc00006016000068e20000726e00007cc800008800000094280000a1520000af900000bef90000cfa10000e1a00000f50f00010a09000120a90001390d0001535500016fa300018e1a0001aedf0001d21a0001f7f50002209c00024c3d00027b0a0002ad350002e2f600031c8400035a1c00039bfb0003e26400042d9a00047de50004d38f00052ee60005903a0005f7df0006662c0006db7a000758280007dc95000869250008fe3d00099c47000a43ae000af4e2000bb052000c7671000d47b6000e2496000f0d8a0010030b00110594001215a0001333a90014602b00159b9e0016e67b001841390019ac4b001b2823001cb52d001e53d2002004760021c77600239d2a002585e2002781e600299173002bb4c0002debf80030373a0032969a00350a1e003791c1003a2d6d003cdd00003fa04800427701004560da00485d70004b6c50004e8cf30051bec6005501200058534b005bb47e005f23e00062a0880066297e0069bdbd006d5c2f007103b30074b31d00786934007c24b8007fe45f0083a6d900876ad1008b2eed008ef1d10092b22200966e85009a259f009dd61d00a17eaf00a51e0d00a8b2f700ac3c3700afb8a500b3272000b6869a00b9d61100bd149300c0413f00c35b4500c661e500c9547400cc325900cefb0b00d1ae1800d44b1d00d6d1cb00d941e700db9b4700ddddd100e0097e00e21e5800e41c7700e6040500e7d53600e9905100eb35a500ecc59100ee407b00efa6d500f0f91c00f237d100f3638100f47cbd00f5841b00f67a3700f75fb100f8352c00f8fb4c00f9b2ba00fa5c1c00faf81c00fb876000fc0a9100fc825400fcef4d00fd521e00fdab6400fdfbbd00fe43c000fe840100febd1000feef7900ff1bc300ff427100ff63ff00ff80e500ff999700ffae8100ffc00a00ffce9600ffda7f00ffe41d00ffebc100fff1b400fff63c00fff99700fffc0000fffda700fffebc00ffff6300ffffc000ffffeb00fffffc00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w64_check: (List.range 256).all (fun i=>get 32 w64 i==z7r 64 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param64: (65*65536^2:Nat)≤528369^2 ∧ (88*65^4*528369:Nat)≤7*65536*1809236986 ∧ (195*88*65^2*528369:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w65:Nat:= 0x700000008000000090000000a0000000c0000000d0000000f000000110000001300000016000000190000001c0000001f00000023000000280000002d00000032000000390000004000000047000000500000005a00000064000000700000007e0000008d0000009d000000b0000000c4000000db000000f4000001100000012f0000015200000178000001a3000001d2000002060000023f0000027f000002c50000031300000369000003c800000430000004a400000523000005ae00000648000006f2000007ac000008790000095a00000a5100000b6100000c8a00000dd100000f36000010be0000126b00001441000016420000187300001ad900001d770000205200002370000026d600002a8b00002e94000032f9000037c100003cf50000429d000048c200004f6f000056ae00005e8b000067110000704e00007a5100008528000090e200009d920000ab490000ba1a0000ca1b0000db610000ee030001021a000117c100012f130001482e000163300001803c00019f730001c0fc0001e4fb00020b9c000235090002616f000290fe0002c3e90002fa65000334a8000372ed0003b5700003fc7100044832000498f80004ef0c00054ab70005ac4800061410000682620006f795000774030007f80800088404000918580009b569000a5b9f000b0b64000bc522000c8949000d5848000e3291000f189700100acd001109a9001215a000132f27001456b300158cb90016d1ab001825fa00198a16001afe69001c835e001e1958001fc0b7002179d5002345070025229b002712d6002915f6002b2c30002d55b1002f92970031e2fa003446e40036be5200394936003be771003e98da00415d370044343e00471d98004a18dd004d259500504339005371300056aed20059fb69005d562d0060be47006432d20067b2dd006b3d65006ed15d00726dae007611340079bac1007d692000811b150084cf5b008884ad008c39c0008fed4800939df800974a85009af1a7009e921a00a22a9e00a5b9fd00a93f0600acb89300b0258a00b384db00b6d58400ba169100bd471c00c0664f00c3736500c66da800c9547400cc273700cee57000d18eae00d4229500d6a0d900d9093e00db5b9c00dd97d800dfbdea00e1cdd900e3c7bb00e5abb300e779f300e932bb00ead65500ec651700eddf6200ef45a100f0984600f1d7ce00f304bb00f41f9500f528eb00f6215000f7095c00f7e1a800f8aad200f9657900fa123b00fab1bb00fb449800fbcb7300fc46ea00fcb79b00fd1e2200fd7b1700fdcf1000fe1aa100fe5e5a00fe9ac500fed06c00feffd100ff297500ff4dd200ff6d5d00ff888800ff9fbe00ffb36600ffc3e200ffd18e00ffdcc000ffe5ca00ffecf800fff29000fff6d200fff9fa00fffc3d00fffdcb00fffecf00ffff6d00ffffc300ffffec00fffffc00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w65_check: (List.range 260).all (fun i=>get 32 w65 i==z7r 65 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param65: (66*65536^2:Nat)≤532417^2 ∧ (88*66^4*532417:Nat)≤7*65536*1937904440 ∧ (188*88*66^2*532417:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w66:Nat:= 0x700000008000000090000000a0000000c0000000d0000000f000000110000001300000016000000180000001b0000001f00000023000000270000002c00000031000000370000003e000000450000004d00000056000000610000006c000000790000008700000096000000a8000000bb000000d1000000e8000001030000012000000140000001640000018c000001b8000001e80000021e000002590000029a000002e20000033100000389000003e900000454000004c900000549000005d7000006720000071d000007d9000008a70000098900000a8100000b9000000cba00000dff00000f64000010ea0000129400001466000016630000188e00001aec00001d810000205200002364000026bb00002a5e00002e53000032a00000374e00003c62000041e7000047e400004e630000556e00005d100000655500006e49000077f90000827300008dc600009a030000a73a0000b57e0000c4e10000d5790000e75b0000fa9f00010f5d000125ae00013daf0001577d00017336000190fc0001b0ef0001d3360001f7f500021f5600024982000276a60002a6f10002da94000311c200034cb200038b9b0003ceb90004164a0004628c0004b3c500050a380005662f0005c7f500062fd700069e260007133700078f5e000812f600089e5a000931e70009cdff000a7305000b215d000bd970000c9ba6000d686b000e402b000f23550010125600110d9f001215a000132ac900144d8900157e4f0016bd8a00180ba60019690c001ad624001c5352001de0f7001f7f6f00212f110022f02e0024c3120026a80100289f37002aa8ea002cc545002ef46a0031367100338b660035f34c00386e17003afbb0003d9bf400404eae004313a10045ea7d0048d2e4004bcc6c004ed6990051f0e000551aa90058534b005b9a10005eee3100624edb0065bb2e0069323b006cb30700703c8e0073cdbf0077657f007b02ac007ea41c0082489d0085eefa008995fa008d3c600090e0ef0094826900981f93009bb733009f481500a2d10a00a650e900a9c69100ad30ed00b08eee00b3df9400b721e800ba550400bd780c00c08a3600c38ac600c6790f00c9547400cc1c6b00ced07700d1702d00d3fb3400d6714200d8d21e00db1d9e00dd53aa00df743600e17f4700e374f100e5555300e7209b00e8d70300ea78cf00ec065000ed7fe100eee5e300f038c400f178f700f2a6f800f3c34600f4ce6800f5c8e900f6b35900f78e4a00f85a5100f9180500f9c7fe00fa6ad600fb012600fb8b8700fc0a9100fc7edd00fce8fe00fd498900fda10f00fdf01e00fe374000fe76fe00feafdc00fee25b00ff0ef500ff362400ff585b00ff760a00ff8f9900ffa57000ffb7ef00ffc77100ffd44e00ffded700ffe75800ffee1900fff35c00fff75d00fffa5500fffc7600fffded00fffee100ffff7500ffffc700ffffee00fffffc00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w66_check: (List.range 264).all (fun i=>get 32 w66 i==z7r 66 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param66: (68*65536^2:Nat)≤540424^2 ∧ (88*68^4*540424:Nat)≤7*65536*2216536973 ∧ (174*88*68^2*540424:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w68:Nat:= 0x700000008000000090000000a0000000c0000000d0000000f000000100000001300000015000000170000001a0000001d0000002100000025000000290000002e000000340000003a0000004100000048000000510000005a00000064000000700000007c0000008a0000009a000000ab000000be000000d3000000eb0000010400000121000001400000016300000189000001b3000001e2000002150000024e0000028c000002d00000031c0000036e000003c90000042d0000049b000005130000059700000627000006c6000007730000083200000902000009e500000ade00000bee00000d1600000e5b00000fbc0000113e000012e3000014ae000016a2000018c200001b1200001d96000020520000234b0000268600002a0800002dd7000031f90000367300003b4e000040900000464200004c6c0000531700005a4d0000621800006a830000739a00007d6a000088000000936a00009fb70000acf80000bb3d0000ca980000db1d0000ece00000fff70001147800012a7b0001421b00015b710001769b000193b60001b2e30001d4410001f7f500021e23000246f20002728a0002a1170002d2c4000307c10003403e00037c6f0003bc89000400c300044959000496850004e88700053fa100059c160005fe2c0006662c0006d461000749180007c4a2000847510008d17a000963730009fd97000aa03f000b4bc9000c0094000cbf01000d8773000e5a4b000f37f0001020c600111534001215a00013227100143c0c001562d8001697380017d99100192a42001a89ac001bf82a001d7616001f03c40020a18600224fa700240e700025de200027bef10029b118002bb4c0002dca0d002ff118003229f4003474a80036d13000393f7f003bbf7c003e51010040f3dd0043a7d300466c97004941d2004c271e004f1c0b00522016005532b50058534b005b8132005ebbb600620214006553820068af25006c141b006f81760072f63f007671750079f211007d77040080ff3800848994008814fb008ba04c008f2a640092b222009636650099b60b009d2ffa00a0a31800a40e5300a7709e00aac8f400ae165900b157da00b48c8d00b7b39600bacc2300bdd56e00c0cebf00c3b76c00c68ed800c9547400cc07c200cea85000d135bc00d3afb200d615ed00d8683800daa66a00dcd06900dee62800e0e7a900e2d4fa00e4ae3300e6737a00e8250100e9c30200eb4dc300ecc59100ee2ac300ef7dba00f0bed900f1ee8f00f30d4e00f41b8d00f519c900f6088200f6e83d00f7b97f00f87cd100f932be00f9dbd200fa789800fb099c00fb8f6c00fc0a9100fc7b9700fce30500fd416400fd973600fde50000fe2b4000fe6a7300fea31200fed59500ff026c00ff2a0800ff4cd200ff6b3300ff858c00ff9c3d00ffafa000ffc00a00ffcdce00ffd93800ffe29200ffea1e00fff01c00fff4c800fff85600fffaf900fffcdc00fffe2900ffff0100ffff8500ffffcd00fffff000fffffc00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w68_check: (List.range 272).all (fun i=>get 32 w68 i==z7r 68 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param68: (70*65536^2:Nat)≤548314^2 ∧ (88*70^4*548314:Nat)≤7*65536*2525376858 ∧ (162*88*70^2*548314:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w70:Nat:= 0x700000008000000090000000a0000000b0000000d0000000e00000010000000120000001400000017000000190000001c0000002000000023000000270000002c00000031000000370000003d000000440000004b000000540000005d0000006800000073000000800000008e0000009d000000ae000000c1000000d6000000ed0000010600000122000001400000016200000187000001b0000001dc0000020e000002440000027f000002c00000030800000356000003ac0000040a00000471000004e10000055d000005e40000067700000718000007c8000008880000095a00000a3f00000b3800000c4800000d7000000eb300001012000011900000132f000014f3000016dd000018f200001b3500001da9000020520000233500002655000029b900002d640000315c000035a800003a4d00003f53000044c000004a9c000050f0000057c400005f210000671100006f9f000078d6000082c200008d70000098ed0000a5470000b28d0000c0d00000d0200000e08f0000f231000105190001195d00012f130001465300015f35000179d50001964d0001b4bb0001d53e0001f7f500021d030002448a00026eb100029b9d0002cb790002fe6d000334a800036e570003abaa0003ecd60004320d00047b870004c97d00051c29000573ca0005d09e000632e600069ae8000708e800077d2f0007f808000879be000902a1000992ff000a2b2d000acb7e000b7448000c25e2000ce0a5000da4ec000e7312000f4b7300102e6d00111c5d001215a000131a9600142b9b0015490c001673470017aaa50018ef81001a4232001ba30c001d1262001e908400201dbc0021ba51002366870025229b0026eec40028cb35002ab818002cb592002ec3c00030e2b50033127e0035531e0037a48d003a06bd003c7991003efce4004190870044343e0046e7c10049aabf004c7cd8004f5da200524ca6005549640058534b005b69c3005e8c270061b9c60064f1e5006833bf006b7e85006ed15d00722b6800758bbb0078f167007c5b75007fc8e8008338c00086a9f8008a1b87008d8c660090fb8a009467e80097d079009b3435009e921a00a1e92800a5386600a87edf00abbba700aeedd900b2149900b52f1400b83c8100bb3c2100be2d4200c10f3c00c3e17500c6a35e00c9547400cbf44400ce826500d0fe7c00d3683d00d5bf6600d803c400da353000dc539100de5ed800e0570300e23c1b00e40e3500e5cd6f00e779f300e913f400ea9bac00ec116000ed755d00eec7f500f0098200f13a6600f25b0500f36bcb00f46d2800f55f8d00f6437300f7195300f7e1a800f89cf100f94bac00f9ee5900fa857a00fb118e00fb931600fc0a9100fc787f00fcdd5c00fd39a400fd8dd200fdda5c00fe1fb800fe5e5a00fe96af00fec92700fef62a00ff1e1f00ff416900ff606800ff7b7700ff92f000ffa72600ffb86b00ffc70a00ffd34c00ffdd7700ffe5ca00ffec8300fff1da00fff60200fff92d00fffb8500fffd3400fffe5c00ffff1d00ffff9200ffffd300fffff100fffffd00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w70_check: (List.range 280).all (fun i=>get 32 w70 i==z7r 70 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param70: (76*65536^2:Nat)≤571330^2 ∧ (88*76^4*571330:Nat)≤7*65536*3656336010 ∧ (132*88*76^2*571330:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w76:Nat:= 0x700000008000000090000000a0000000b0000000c0000000e0000000f000000110000001300000015000000170000001a0000001c0000001f00000023000000260000002a0000002f00000034000000390000003f000000460000004d000000550000005e00000067000000720000007d0000008a00000097000000a6000000b7000000c9000000dd000000f20000010a00000124000001400000015f00000181000001a6000001ce000001fa000002290000025e00000296000002d40000031700000361000003b00000040700000465000004cc0000053b000005b400000637000006c60000076000000808000008be0000098300000a5800000b3f00000c3900000d4800000e6d00000fa9000010ff0000127100001400000015b0000017810000197700001b9500001ddd00002052000022f8000025d3000028e500002c3300002fc100003394000037b100003c1b000040da000045f200004b6a000051490000579400005e530000658f00006d4f0000759b00007e7e000088000000922c00009d0d0000a8ad0000b51a0000c25f0000d08b0000dfaa0000efcd000101020001135a000126e700013bba000151e7000169810001829e00019d540001b9b90001d7e70001f7f5000219ff00023e210002647600028d1e0002b8380002e5e4000316450003497f00037fb50003b90f0003f5b5000435cf0004798a0004c11000050c9100055c3c0005b042000608d60006662c0006c87a00072ff700079cdd00080f67000887cf0009065400098b35000a16b2000aa90c000b4287000be367000c8bf0000d3c69000df519000eb647000f803d0010534200112fa0001215a00013058c0013ffae0015044d001613b200172e25001853ec0019854b001ac287001c0be1001d6198001ec3ea002033100021af43002338b60024cf990026741a0028265f0029e68c002bb4c0002d9114002f7b9b0031746300337b73003590cb0037b4650039e635003c2624003e74180040cfeb004339710045b076004834bd004ac600004d63f200500e3d0052c480005586550058534b005b2aea005e0cb20060f8190063ec8f0066e97c0069ee41006cfa3700700cb200732500007642690079642e007c8990007fb1c80082dc0d0086079500893390008c5f31008f89a70092b2220095d7d40098f9ed009c17a1009f302800a242ba00a54e9400a852f900ab4f3000ae428500b12c4b00b40bdb00b6e09500b9a9e100bc672f00bf17f800c1bbbc00c4520400c6da6300c9547400cbbfde00ce1c4d00d0697b00d2a72800d4d51f00d6f33500d9014700daff3b00dced0200deca9200e097ed00e2551c00e4022f00e59f3e00e72c6900e8a9d700ea17b400eb763400ecc59100ee060700ef37dc00f05b5800f170c700f2787900f372c300f45ffc00f5407f00f614a700f6dcd400f7996500f84abd00f8f13e00f98d4c00fa1f4c00faa7a200fb26b200fb9ce000fc0a9100fc702700fcce0400fd248900fd741600fdbd0800fdffbb00fe3c8b00fe73d000fea5e100fed31100fefbb300ff201700ff408a00ff5d5500ff76c300ff8d1700ffa09500ffb17c00ffc00a00ffcc7900ffd70000ffdfd300ffe72500ffed2300fff1f900fff5d100fff8cf00fffb1600fffcc700fffdfd00fffed200ffff5d00ffffb100ffffdf00fffff500fffffd00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w76_check: (List.range 304).all (fun i=>get 32 w76 i==z7r 76 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param76: (85*65536^2:Nat)≤604213^2 ∧ (88*85^4*604213:Nat)≤7*65536*6050210285 ∧ (100*88*85^2*604213:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w85:Nat:= 0x70000000800000009000000090000000a0000000c0000000d0000000e0000000f00000011000000130000001400000016000000190000001b0000001d0000002000000023000000270000002a0000002e00000033000000370000003d00000042000000480000004f000000560000005e00000066000000700000007a00000085000000900000009d000000ab000000ba000000cb000000dc000000f0000001040000011b000001330000014e0000016a00000189000001ab000001cf000001f6000002200000024e0000027f000002b4000002ee0000032c0000036e000003b60000040400000458000004b2000005130000057b000005ec00000665000006e7000007730000080a000008ac0000095a00000a1500000ade00000bb500000c9d00000d9500000e9f00000fbc000010ef00001237000013960000150e000016a20000185100001a1f00001c0d00001e1d00002052000022ae00002533000027e500002ac500002dd70000311e0000349d0000385800003c530000409000004515000049e600004f070000547d00005a4d0000607c0000671100006e110000758200007d6a000085d200008ebf0000983a0000a24a0000acf80000b84d0000c4510000d10f0000de900000ece00000fc0900010c1700011d1600012f130001421b0001563c00016b8400018202000199c70001b2e30001cd660001e963000206ec00022615000246f20002699700028e1b0002b4930002dd18000307c1000334a8000363e6000395980003c9d8000400c300043a78000477150004b6bb0004f98900053fa1000589270005d63e0006270c00067bb50006d46100073137000792610007f808000862570008d17a0009459d0009beee000a3d9c000ac1d5000b4bc9000bdba9000c71a8000d0df5000db0c6000e5a4b000f0aba000fc2450010812200114784001215a00012ebab0013c9d80014b05c00159f6b00169738001797f60018a1d60019b50a001ad1c1001bf82a001d2873001e62c8001fa7520020f63b00224fa70023b3bc0025229b00269c620028212e0029b118002b4c37002cf29b002ea45600306171003229f40033fde30035dd3d0037c7fc0039be16003bbf7c003dcc1b003fe3db0042069c0044343e00466c970048af79004afcb3004d540a004fb542005220160054943f0057116c0059974c005c2583005ebbb60061597f0063fe760066aa2f00695c38006c141b006ed15d0071938100745a04007724620079f211007cc288007f95370082699100853f03008814fb008aeae5008dc02c0090943c009366800096366500990356009bccc3009e921a00a152ce00a40e5300a6c41f00a973ad00ac1c7a00aebe0700b157da00b3e97a00b6727700b8f26300bb68d700bdd56e00c037cb00c28f9700c4dc7e00c71e3500c9547400cb7efc00cd9d9100cfafff00d1b61800d3afb200d59cac00d77ce800d9505100db16d500dcd06900de7d0700e01cb000e1af6800e3353900e4ae3300e61a6900e779f300e8ccef00ea137d00eb4dc300ec7be700ed9e1800eeb48400efbf5d00f0bed900f1b33000f29c9d00f37b5b00f44faa00f519c900f5d9fb00f6908300f73da600f7e1a800f87cd100f90f6700f999b200fa1bfa00fa968500fb099c00fb758800fbda8e00fc38f600fc910700fce30500fd2f3700fd75e000fdb74300fdf3a300fe2b4000fe5e5a00fe8d2f00feb7fc00fedefd00ff026c00ff228200ff3f7500ff597b00ff70c700ff858c00ff97fa00ffa83e00ffb68700ffc2ff00ffcdce00ffd71d00ffdf1000ffe5ca00ffeb6f00fff01c00fff3f100fff70900fff97d00fffb6700fffcdc00fffdf000fffeb600ffff3f00ffff9700ffffcd00ffffeb00fffff900fffffe00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w85_check: (List.range 340).all (fun i=>get 32 w85 i==z7r 85 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param85: (96*65536^2:Nat)≤642120^2 ∧ (88*96^4*642120:Nat)≤7*65536*10461785966 ∧ (73*88*96^2*642120:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w96:Nat:= 0x70000000800000008000000090000000a0000000b0000000c0000000d0000000e0000000f0000001100000012000000140000001500000017000000190000001b0000001e000000200000002300000026000000290000002c0000003000000034000000380000003d00000042000000470000004d00000053000000590000006100000068000000710000007a000000830000008d00000099000000a4000000b1000000bf000000ce000000de000000ef00000101000001150000012a0000014000000158000001720000018e000001ac000001cc000001ee000002130000023a0000026400000291000002c2000002f50000032c00000367000003a6000003e9000004310000047e000004d00000052800000586000005ea00000654000006c60000073f000007c10000084b000008de0000097a00000a2100000ad300000b9000000c5a00000d3000000e1500000f080000100a0000111d0000124100001378000014c200001621000017950000192100001ac500001c8300001e5c00002052000022670000249c000026f30000296e00002c0f00002ed7000031cb000034eb0000383900003bba00003f6f0000435b0000478000004be4000050870000556e00005a9d00006016000065df00006bfb0000726e0000793c0000806c0000880000008fff0000986e0000a1520000aab10000b4910000bef90000c9ef0000d5790000e1a00000ee6a0000fbe000010a09000118ed000128960001390d00014a5b00015c8900016fa3000183b3000198c30001aedf0001c6130001de6c0001f7f5000212bd00022ed000024c3d00026b1300028b600002ad350002d0a20002f5b600031c840003451d00036f9400039bfb0003ca670003faea00042d9a0004628c000499d70004d38f00050fcd00054ea90005903a0005d49a00061be10006662c0006b39300070433000758280007af8e00080a83000869250008cb91000931e700099c47000a0ad0000a7da3000af4e2000b70ad000bf127000c7671000d00b0000d9006000e2496000ebe84000f5df50010030b0010adec00115ebd001215a00012d2bc001396330014602b001530c70016082b0016e67b0017cbda0018b8690019ac4b001aa7a2001baa8d001cb52d001dc7a0001ee2040020047600212f11002261f000239d2a0024e0d900262d11002781e60028df6a002a45ae002bb4c0002d2cad002ead7e0030373a0031c9e80033658900350a1e0036b7a500386e17003a2d6d003bf59c003dc695003fa0480041829f00436d83004560da00475c8500496064004b6c50004d8022004f9bae0051bec60053e93700561acc0058534b005a9279005cd816005f23e0006175900063ccde0066297e00688b22006af179006d5c2f006fcaec00723d5a0074b31d00772bd70079a72b007c24b8007ea41c008124f30083a6d9008629690088ac3c008b2eed008db112009032470092b2220095303e0097ac35009a259f009c9c19009f0f3f00a17eaf00a3ea0700a650e900a8b2f700ab0fd600ad672c00afb8a500b203ea00b448ab00b6869a00b8bd6b00baecd500bd149300bf346400c14c0800c35b4500c561e200c75fad00c9547400cb400c00cd224b00cefb0b00d0ca2d00d28f9000d44b1d00d5fcbb00d7a45900d941e700dad55a00dc5eaa00ddddd100df52ce00e0bda400e21e5800e374f100e4c17b00e6040500e73c9e00e86b5b00e9905100eaab9a00ebbd5000ecc59100edc47b00eeba3100efa6d500f08a8d00f1657e00f237d100f301b000f3c34600f47cbd00f52e4400f5d80700f67a3700f7150200f7a89900f8352c00f8baec00f93a0b00f9b2ba00fa252b00fa919000faf81c00fb58fe00fbb46b00fc0a9100fc5ba300fca7d200fcef4d00fd324500fd70e800fdab6400fde1e900fe14a400fe43c000fe6f6900fe97cb00febd1000fedf6000fefee400ff1bc300ff362400ff4e2c00ff63ff00ff77c000ff899300ff999700ffa7ed00ffb4b400ffc00a00ffca0c00ffd2d500ffda7f00ffe12500ffe6de00ffebc100ffefe400fff35c00fff63c00fff89700fffa7d00fffc0000fffd2d00fffe1200fffebc00ffff3500ffff8900ffffc000ffffe100fffff300fffffc00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w96_check: (List.range 384).all (fun i=>get 32 w96 i==z7r 96 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param96: (110*65536^2:Nat)≤687348^2 ∧ (88*110^4*687348:Nat)≤7*65536*19304213649 ∧ (52*88*110^2*687348:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w110:Nat:= 0x70000000800000008000000090000000a0000000a0000000b0000000c0000000d0000000e0000000f000000100000001100000013000000140000001600000017000000190000001b0000001d0000001f000000210000002300000026000000290000002c0000002f0000003200000036000000390000003e00000042000000470000004b00000051000000560000005c000000630000006a0000007100000079000000810000008a000000930000009d000000a8000000b3000000bf000000cc000000da000000e8000000f8000001080000011a0000012c00000140000001550000016c000001830000019d000001b8000001d4000001f20000021200000234000002590000027f000002a8000002d30000030100000331000003650000039c000003d5000004130000045400000499000004e10000052f00000580000005d70000063200000693000006fa00000766000007d900000852000008d30000095a000009e900000a8100000b2100000bca00000c7c00000d3800000dff00000ed100000faf000010990000119000001294000013a7000014c8000015f90000173b0000188e000019f400001b6c00001cf900001e9a0000205200002221000024090000260a0000282600002a5e00002cb300002f28000031bd000034730000374e00003a4d00003d74000040c30000443d000047e400004bba00004fc0000053fa0000586900005d10000061f20000671100006c7000007211000077f900007e29000084a500008b700000928e00009a030000a1d10000a9fe0000b28d0000bb820000c4e10000ceb00000d8f20000e3ac0000eee40000fa9f000106e2000113b20001211600012f1300013daf00014cf200015ce000016d8200017ede000190fc0001a3e20001b7990001cc290001e19a0001f7f500020f420002278a000240d700025b32000276a60002933c0002b0fe0002cff90002f036000311c2000334a8000358f400037eb20003a5ef0003ceb90003f91d00042528000452e90004826d0004b3c50004e6fe00051c290005535600058c940005c7f500060588000645600006878f0006cc250007133700075cd60007a9150007f808000849c300089e5a0008f5e10009506d0009ae14000a0ee9000a7305000ada7b000b4563000bb3d3000c25e2000c9ba6000d1538000d92ad000e141f000e99a4000f2355000fb149001043990010da5d001175ac001215a00012ba50001363d5001412470014c5bd00157e4f00163c160016ff290017c79e0018958d0019690c001a4232001b2114001c05c8001cf062001de0f7001ed79b001fd4610020d75a0021e0990022f02e0024062a0025229b0026459000276f1500289f370029d601002b137d002c57b3002da2ab002ef46a00304cf60031ac510033127e00347f7d0035f34c00376de90038ef4f003a7779003c065d003d9bf4003f38300040db06004284650044343e0045ea7d0047a70d004969d8004b32c5004d01b9004ed6990050b1450052919d0054777e005662c50058534b005a48e8005c4371005e42bc0060469a00624edb00645b4f00666bc300688002006a97d6006cb307006ed15d0070f29e0073168c00753cec0077657f00799006007bbc42007de9f0008018cf0082489d008479160086a9f80088dafc008b0be1008d3c60008f6c3600919b1d0093c8d20095f51000981f93009a4817009c6e5a009e921a00a0b31500a2d10a00a4ebb900a702e500a9164e00ab25ba00ad30ed00af37ad00b139c200b336f600b52f1400b721e800b90f4100baf6ef00bcd8c400beb49500c08a3600c2598200c4225000c5e47e00c79fea00c9547400cb01ff00cca86f00ce47ab00cfdf9c00d1702d00d2f94b00d47ae600d5f4f000d7675b00d8d21e00da353000db908c00dce42c00de301000df743600e0b0a000e1e55200e3125100e437a400e5555300e66b6a00e779f300e880fd00e9809600ea78cf00eb69ba00ec536900ed35f100ee116800eee5e300efb37b00f07a4900f13a6600f1f3ec00f2a6f800f353a400f3fa0e00f49a5400f5349200f5c8e900f6577700f6e05c00f763b700f7e1a800f85a5100f8cdd200f93c4b00f9a5de00fa0aac00fa6ad600fac67d00fb1dc200fb70c700fbbfab00fc0a9100fc519900fc94e200fcd48d00fd10bb00fd498900fd7f1900fdb18800fde0f500fe0d7d00fe374000fe5e5a00fe82e700fea50300fec4cc00fee25b00fefdcb00ff173700ff2eb700ff446600ff585b00ff6aaf00ff7b7700ff8acc00ff98c300ffa57000ffb0ea00ffbb4300ffc49000ffcce300ffd44e00ffdae200ffe0b100ffe5ca00ffea3d00ffee1900fff16b00fff44100fff6a700fff8aa00fffa5500fffbb300fffccd00fffdad00fffe5c00fffee100ffff4400ffff8a00ffffbb00ffffda00ffffee00fffff800fffffd00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w110_check: (List.range 440).all (fun i=>get 32 w110 i==z7r 110 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param110: (118*65536^2:Nat)≤711904^2 ∧ (88*118^4*711904:Nat)≤7*65536*26476109213 ∧ (44*88*118^2*711904:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w118:Nat:= 0x7000000080000000800000009000000090000000a0000000b0000000c0000000c0000000d0000000e0000000f000000100000001100000013000000140000001500000017000000180000001a0000001c0000001e00000020000000220000002400000027000000290000002c0000002f0000003200000036000000390000003d00000041000000450000004a0000004e00000053000000590000005f000000650000006b00000072000000790000008100000089000000920000009b000000a5000000af000000ba000000c6000000d2000000e0000000ed000000fc0000010c0000011c0000012e0000014000000154000001690000017e00000196000001ae000001c8000001e4000002010000021f000002400000026200000286000002ad000002d5000003000000032d0000035d0000038f000003c4000003fd0000043800000476000004b8000004fe0000054700000594000005e60000063c00000697000006f60000075b000007c500000835000008ab00000927000009a900000a3300000ac300000b5c00000bfc00000ca500000d5600000e1100000ed500000fa30000107d00001161000012510000134d000014550000156c00001690000017c30000190500001a5800001bbb00001d3000001eb70000205200002201000023c50000259f000027910000299a00002bbd00002dfa00003052000032c70000355b0000380d00003ae100003dd6000040ef0000442e0000479300004b2100004ed9000052bd000056cf00005b1100005f840000642c0000690a00006e20000073720000790000007ece000084de00008b34000091d1000098b900009fef0000a7750000af500000b7820000c0100000c8fb0000d2490000dbfd0000e61a0000f0a60000fba4000107180001130800011f7700012c6b000139e9000147f500015695000165cf000175a7000186250001974d0001a9260001bbb60001cf040001e3170001f7f500020da60002243000023b9c000253f100026d38000287770002a2b90002bf040002dc630002fadf00031a8000033b5100035d5a000380a70003a5420003cb350003f28a00041b4e0004458c0004714f00049ea20004cd930004fe2e0005307f0005649400059a790005d23c00060beb00064795000685460006c50f000706fe00074b21000791890007da4500082566000872fa0008c313000915c200096b170009c323000a1df8000a7ba8000adc44000b3fde000ba689000c1057000c7d5a000ceda6000d614d000dd862000e52f9000ed124000f52f8000fd887001061e60010ef270011805f001215a00012aeff00134c900013ee650014949200153f2a0015ee410016a1eb00175a380018173d0018d90c00199fb7001a6b50001b3be8001c1191001cec5c001dcc58001eb197001f9c2700208c170021817700227c5300237cb9002482b600258e5500269fa20027b6a60028d36c0029f5fc002b1e5e002c4c99002d80b3002ebab1002ffa970031406700328c230033ddcd00353564003692e60037f64f00395f9d003acec9003c43cd003dbea1003f3f3b0040c591004251970043e33e00457a77004717340048b960004a60ea004c0dbb004dbfbf004f76dc005132fa0052f3fe0054b9cb005684450058534b005a26be005bfe7a005dda5e005fba4300619e050063857a0065707c00675edf0069507a006b451e006d3c9f006f36cf0071337d0073327a007533930077369700793b52007b4190007d491e007f51c500815b50008365880085703800877b2900898622008b90ec008d9b51008fa5180091ae0b0093b5f00095bc920097c1b90099c52e009bc6bb009dc62b009fc34700a1bddc00a3b5b500a5aaa000a79c6800a98ade00ab75d100ad5d1000af406e00b11fbc00b2fad000b4d17c00b6a39900b870fd00ba398200bbfd0100bdbb5600bf745f00c127fb00c2d60900c47e6b00c6210500c7bdbb00c9547400cae51900cc6f9300cdf3cd00cf71b500d0e93900d25a4900d3c4d700d528d800d6863f00d7dd0400d92d1e00da768900dbb93f00dcf53c00de2a8000df590a00e080dc00e1a1f700e2bc6100e3d01d00e4dd3400e5e3ac00e6e39000e7dce800e8cfc100e9bc2700eaa22800eb81d200ec5b3500ed2e6100edfb6800eec25c00ef835100f03e5900f0f38a00f1a2f900f24cbb00f2f0e800f38f9500f428dc00f4bcd300f54b9400f5d53700f659d500f6d98800f7546a00f7ca9500f83c2200f8a92e00f911d100f9762700f9d64b00fa325700fa8a6700fade9500fb2efc00fb7bb600fbc4df00fc0a9100fc4ce600fc8bf900fcc7e400fd00bf00fd36a600fd69b100fd99fa00fdc79900fdf2a700fe1b3c00fe417000fe655b00fe871300fea6af00fec44600fedfef00fef9bd00ff11c800ff282300ff3ce200ff501b00ff61e000ff724300ff815900ff8f3300ff9be200ffa77700ffb20400ffbb9800ffc44400ffcc1500ffd31c00ffd96500ffdf0000ffe3f800ffe85b00ffec3500ffef9100fff27b00fff4fc00fff72100fff8f100fffa7600fffbb800fffcc000fffd9600fffe3f00fffec300ffff2700ffff7200ffffa700ffffcc00ffffe300fffff200fffffa00fffffe00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w118_check: (List.range 472).all (fun i=>get 32 w118 i==z7r 118 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param118: (127*65536^2:Nat)≤738554^2 ∧ (88*127^4*738554:Nat)≤7*65536*36855460329 ∧ (36*88*127^2*738554:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w127:Nat:= 0x7000000080000000800000009000000090000000a0000000a0000000b0000000c0000000d0000000e0000000e0000000f00000010000000110000001300000014000000150000001600000018000000190000001b0000001d0000001f00000020000000230000002500000027000000290000002c0000002f0000003200000035000000380000003b0000003f00000043000000470000004b0000005000000054000000590000005f000000640000006a00000071000000770000007e000000860000008e000000960000009f000000a8000000b2000000bc000000c7000000d3000000df000000ec000000f900000108000001170000012700000138000001490000015c00000170000001840000019a000001b1000001c9000001e3000001fe0000021a0000023800000257000002780000029b000002c0000002e60000030f000003390000036600000395000003c7000003fb000004320000046c000004a8000004e80000052b00000571000005bb000006090000065a000006b00000070a00000768000007cb00000833000008a0000009130000098b00000a0900000a8d00000b1800000ba900000c4100000ce100000d8900000e3800000ef000000fb10000107b0000114e0000122c00001314000014070000150500001610000017260000184a0000197b00001abb00001c0900001d6600001ed400002052000021e2000023840000253900002701000028de00002ad100002cda00002efa0000313300003384000035f00000387700003b1b00003ddc000040bc000043bc000046de00004a2200004d8a00005118000054cc000058a900005cb1000060e300006544000069d300006e9400007387000078b000007e0f000083a70000897b00008f8b000095dc00009c6e0000a3450000aa630000b1cb0000b97f0000c1830000c9d80000d2820000db850000e4e30000ee9f0000f8bd0001034100010e2e00011987000125510001318f00013e4600014b790001592d000167670001762a0001857b000195600001a5dd0001b6f70001c8b40001db180001ee2a000201ee0002166b00022ba7000241a70002587300027010000288850002a1d90002bc120002d7390002f3530003106900032e8300034da700036ddf00038f320003b1a80003d54b0003fa2200042038000447940004704100049a490004c5b30004f28c000520dc000550af0005820e0005b5050005e99e00061fe5000657e5000691aa0006cd3f00070ab000074a0a00078b590007cea90008140700085b810008a5230008f0fa00093f1400098f800009e24a000a3780000a8f31000ae96c000b463e000ba5b7000c07e4000c6cd6000cd49a000d3f41000dacd9000e1d72000e911c000f07e5000f81dd000fff1400107f9a0011037e00118ad0001215a00012a3fe001335f90013cba000146505001502350015a341001648380016f12900179e2300184f350019046e0019bddc001a7b8e001b3d92001c03f5001ccec5001d9e10001e71e2001f4a480020274d002108fe0021ef670022da900023ca870024bf530025b8ff0026b7920027bb170028c3940029d10f002ae391002bfb1d002d17b9002e396a002f603300308c160031bd160032f33300342e6e00356ec60036b43a0037fec700394e69003aa31d003bfcdd003d5ba3003ebf6800402822004195c90043085300447fb40045fbdf00477cc70049025d004a8c91004c1b53004dae90004f46350050e22e00528266005426c60055cf3800577ba100592bea005adff6005c97aa005e52ea006011970061d393006398be006560f800672c1e0068fa0e006acaa4006c9dbd006e733400704ae1007224a0007400480075ddb10077bcb300799d25007b7edd007d61b1007f457500812a0000830f250084f4b80086da8f0088c07b008aa652008c8be6008e710c009055950092395600941c230095fdcf0097de2e0099bd13009b9a55009d75c6009f4f3d00a1269000a2fb9300a4ce1f00a69e0a00a86b2c00aa355e00abfc7900adc05700af80d400b13dca00b2f71600b4ac9700b65e2900b80bae00b9b50400bb5a0f00bcfaaf00be96ca00c02e4300c1c10100c34ee900c4d7e600c65bdf00c7dac000c9547400cac8e900cc380b00cda1cb00cf061900d064e600d1be2700d311ce00d45fd200d5a82900d6eacb00d827b100d95ed400da903000dbbbc200dce18700de017e00df1ba700e0300100e13e9000e2475500e34a5600e4479600e53f1b00e630ed00e71d1300e8039400e8e47c00e9bfd300ea95a500eb65fd00ec30e800ecf67300edb6ac00ee71a100ef276100efd7fd00f0838300f12a0500f1cb9500f2684300f3002200f3934400f421bd00f4ab9f00f530ff00f5b1f000f62e8600f6a6d600f71af400f78af500f7f6ef00f85ef600f8c31f00f9238100f9802f00f9d94100fa2ecb00fa80e300facf9f00fb1b1300fb635600fba87d00fbea9d00fc29cc00fc661e00fc9fa800fcd68000fd0aba00fd3c6a00fd6ba500fd987f00fdc30c00fdeb6000fe118e00fe35a800fe57c300fe77f100fe964400feb2ce00fecda200fee6d000fefe6a00ff148200ff292700ff3c6900ff4e5a00ff5f0800ff6e8300ff7cda00ff8a1b00ff965400ffa19400ffabe800ffb55d00ffbe0100ffc5de00ffcd0300ffd37900ffd94d00ffde8a00ffe33a00ffe76700ffeb1b00ffee6000fff13f00fff3c000fff5ec00fff7cb00fff96300fffabd00fffbdf00fffccf00fffd9400fffe3300fffeb100ffff1300ffff5e00ffff9600ffffbd00ffffd900ffffeb00fffff500fffffb00fffffe00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w127_check: (List.range 508).all (fun i=>get 32 w127 i==z7r 127 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param127: (137*65536^2:Nat)≤767080^2 ∧ (88*137^4*767080:Nat)≤7*65536*51835540302 ∧ (30*88*137^2*767080:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w137:Nat:= 0x7000000070000000800000008000000090000000a0000000a0000000b0000000b0000000c0000000d0000000e0000000f0000000f00000010000000110000001200000014000000150000001600000017000000190000001a0000001c0000001d0000001f00000021000000230000002500000027000000290000002b0000002e000000300000003300000036000000390000003c0000004000000043000000470000004b0000004f00000054000000580000005d00000062000000680000006e000000740000007a00000081000000880000008f000000970000009f000000a7000000b0000000ba000000c4000000ce000000d9000000e5000000f1000000fe0000010c0000011a0000012900000138000001490000015a0000016c0000017f00000193000001a8000001be000001d5000001ed00000206000002210000023d0000025a0000027900000299000002bb000002de000003030000032a000003530000037e000003aa000003d90000040b0000043e00000474000004ac000004e80000052500000566000005aa000005f10000063b00000689000006db0000073000000789000007e600000847000008ad0000091800000987000009fc00000a7500000af500000b7a00000c0400000c9600000d2d00000dcc00000e7100000f1e00000fd20000108e0000115300001220000012f7000013d6000014bf000015b3000016b1000017ba000018ce000019ee00001b1b00001c5400001d9b00001eef00002052000021c400002346000024d70000267a0000282e000029f400002bcd00002dba00002fba000031d0000033fc0000363f0000389900003b0c00003d980000403f00004300000045df000048da00004bf400004f2e0000528900005605000059a500005d6a00006154000065650000699f00006e03000072930000775000007c3b00008157000086a500008c26000091de000097cc00009df40000a4580000aaf90000b1d90000b8fb0000c0610000c80d0000d0020000d8420000e0cf0000e9ac0000f2dc0000fc610001063e0001107700011b0d000126050001316100013d2400014952000155ee000162fc0001707f00017e7b00018cf300019bec0001ab6a0001bb700001cc020001dd260001eedf0002013200021424000227b800023bf5000250df0002667b00027ccf000293df0002abb20002c44c0002ddb30002f7ee0003130200032ef500034bce000369930003884b0003a7fb0003c8ac0003ea6300040d2800043103000455fa00047c150004a35b0004cbd50004f58b0005208400054cc900057a630005a9590005d9b400060b7e00063ebf000673810006a9cc0006e1ab00071b26000756480007931b0007d1a8000811f90008541a000898140008ddf2000925bf00096f850009bb50000a092b000a5921000aab3d000aff8a000b5616000baeea000c0a13000c679c000cc792000d2a01000d8ef5000df67a000e609c000ecd68000f3cea000faf2f0010244200109c3100111708001194d4001215a00012997a0013206f0013aa8a001437d80014c86500155c3e0015f37000168e0500172c0b0017cd8d0018729700191b350019c773001a775b001b2af9001be258001c9d83001d5c84001e1f66001ee633001fb0f400207fb30021527a00222951002304410023e3520024c68b0025adf5002699960027897500287d9800297604002a72c0002b73cf002c7936002d82f9002e911a002fa39c0030ba820031d5cc0032f57c003419910035420b00366ee90037a0290038d5c9003a0fc5003b4e19003c90c1003dd7b8003f22f7004072770041c63100431e1d00447a300045da6200473ea60048a6f3004a133a004b8370004cf786004e6f6d004feb1500516a6e0052ed67005473ee0055fdef00578b5700591c12005ab009005c4729005de158005f7e8000611e890062c159006466d700660ee80067b97100696657006b157c006cc6c5006e7a1200702f470071e64500739eeb0075591b007714b30078d195007a8f9d007c4eac007e0e9e007fcf52008190a600835277008514a10086d70300889978008a5bdd008c1e0e008ddfe9008fa14a0091620d0093220f0094e12c00969f4100985c2b009a17c8009bd1f4009d8a8e009f417200a0f68000a2a99600a45a9300a6095700a7b5c100a95fb200ab070b00acabad00ae4d7a00afec5600b1882200b320c400b4b62000b6481b00b7d69b00b9618700bae8c700bc6c4200bdebe300bf679200c0df3c00c252ca00c3c22a00c52d4a00c6941600c7f67f00c9547400caade700cc02c800cd530a00ce9ea200cfe58300d127a200d264f600d39d7700d4d11b00d5ffdc00d729b400d84e9d00d96e9200da899000db9f9500dcb09e00ddbca900dec3b700dfc5c800e0c2dd00e1baf800e2ae1c00e39c4c00e4858c00e569e100e6495100e723e200e7f99a00e8ca8100e9969f00ea5dfd00eb20a400ebde9d00ec97f300ed4cb100edfce200eea89100ef4fca00eff29b00f0911100f12b3800f1c11e00f252d200f2e06200f369dc00f3ef5000f470cd00f4ee6200f5681f00f5de1400f6505200f6bee800f729e700f7916000f7f56300f8560100f8b34b00f90d5300f9642900f9b7de00fa088400fa562b00faa0e500fae8c300fb2dd600fb702f00fbafe000fbecf900fc278a00fc5fa600fc955c00fcc8be00fcf9db00fd28c400fd558a00fd803c00fda8ea00fdcfa500fdf47b00fe177d00fe38b900fe583f00fe761d00fe926200fead1d00fec65c00fede2c00fef49d00ff09ba00ff1d9200ff303200ff41a700ff51fc00ff614000ff6f7d00ff7cc000ff891400ff948500ff9f1e00ffa8e900ffb1f100ffba4100ffc1e300ffc8df00ffcf4100ffd51100ffda5700ffdf1d00ffe36b00ffe74a00ffeac000ffedd500fff09200fff2fc00fff51b00fff6f400fff88f00fff9f000fffb1e00fffc1d00fffcf300fffda500fffe3600fffeab00ffff0900ffff5100ffff8800ffffb100ffffcf00ffffe300fffff000fffff800fffffc00ffffff00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w137_check: (List.range 548).all (fun i=>get 32 w137 i==z7r 137 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param137: (147*65536^2:Nat)≤794582^2 ∧ (88*147^4*794582:Nat)≤7*65536*71172588822 ∧ (25*88*147^2*794582:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w147:Nat:= 0x700000007000000080000000800000009000000090000000a0000000b0000000b0000000c0000000c0000000d0000000e0000000f000000100000001000000011000000120000001300000014000000150000001700000018000000190000001b0000001c0000001e0000001f00000021000000230000002500000026000000290000002b0000002d0000002f0000003200000035000000370000003a0000003d0000004000000044000000470000004b0000004f00000053000000570000005c00000061000000660000006b00000070000000760000007c000000820000008900000090000000970000009f000000a7000000af000000b8000000c1000000cb000000d5000000df000000ea000000f6000001020000010f0000011c0000012a000001390000014800000158000001690000017a0000018d000001a0000001b4000001c9000001df000001f60000020e00000227000002410000025c0000027900000297000002b7000002d7000002f90000031d000003430000036a00000392000003bd000003e900000418000004480000047b000004b0000004e7000005210000055d0000059c000005dd0000062100000669000006b30000070000000751000007a6000007fd00000859000008b90000091c00000984000009f000000a6100000ad700000b5100000bd100000c5600000ce000000d7000000e0600000ea300000f4600000fef0000109f0000115700001216000012dd000013ac00001484000015640000164d000017400000183c0000194200001a5300001b6f00001c9600001dc800001f0700002052000021ab000023100000248400002606000027980000293800002ae900002cab00002e7e000030630000325a0000346500003683000038b600003aff00003d5d00003fd30000425f00004505000047c300004a9c00004d90000050a0000053cd0000571700005a8100005e0b000061b5000065820000697200006d87000071c10000762200007aac00007f5f0000843d0000894700008e7f000093e60000997e00009f480000a5470000ab7a0000b1e50000b88a0000bf680000c6840000cdde0000d5790000dd570000e5790000ede10000f6930000ff90000108da0001127400011c60000126a10001313900013c2a000147790001532600015f3500016baa00017886000185cd000193820001a1a80001b0430001bf550001cee20001deee0001ef7c000200900002122d000224580002371400024a6600025e50000272d90002880300029dd30002b44e0002cb790002e3570002fbed0003154200032f5800034a36000365e10003825e00039fb20003bde30003dcf60003fcf100041dda00043fb60004628c000486630004ab3f0004d1280004f823000520380005496e000573ca00059f540005cc130005fa0e0006294c000659d500068bb00006bee50006f37b0007297a000760ea000799d40007d43f0008103300084db900088cda0008cd9e0009100d0009543000099a110009e1b7000a2b2d000a767b000ac3ab000b12c6000b63d5000bb6e1000c0bf5000c631a000cbc59000d17bd000d754f000dd519000e3725000e9b7c000f022a000f6b38000fd6b00010449c0010b506001127f900119d7e001215a00012906900130de300138e1800141113001496dc00151f7f0015ab05001639780016cae200175f4d0017f6c20018914b00192ef10019cfbe001a73ba001b1af0001bc567001c7329001d243e001dd8af001e9084001f4bc500200a790020cca90021925b00225b97002328640023f8c80024ccc90025a46e00267fbc00275eb900284169002927d1002a11f6002affdc002bf185002ce6f7002de032002edd39002fde0f0030e2b50031eb2c0032f7740034078e00351b7a0036333500374ec000386e1700399139003ab823003be2d1003d1140003e4369003f79490040b2da0041f015004330f30044756d0045bd7a004709130048582d0049aabf004b00be004c5a1f004db6d6004f16d700507a150051e08200534a110054b6b100562654005798ea00590e62005a86ab005c01b4005d7f68005effb70060828b006207d200638f77006519640066a583006833bf0069c401006b5632006cea3b006e8002007017700071b06c00734add0074e6a8007683b5007821e80079c127007b6156007d025c007ea41c0080467a0081e95b00838ca2008530330086d3f2008877c3008a1b87008bbf24008d627c008f05720090a7ea009249c70093eaec00958b3c00972a9c0098c8ef009a6619009c01fd009d9c80009f358700a0ccf600a262b100a3f69f00a588a500a718a900a8a69000aa324300abbba700ad42a500aec72400b0490d00b1c84800b344c000b4be5d00b6350b00b7a8b400b9194300ba86a600bbf0c900bd579900bebb0300c01af700c1776300c2d03800c4256600c576de00c6c49100c80e7200c9547400ca968c00cbd4ac00cd0ecb00ce44de00cf76dc00d0a4bb00d1ce7400d2f3ff00d4155500d5327000d64b4a00d75fdf00d8702b00d97c2900da83d700db873200dc863a00dd80ec00de774900df695000e0570300e1406200e2257000e3062e00e3e2a100e4bacc00e58eb200e65e5800e729c300e7f0f900e8b40000e972de00ea2d9a00eae43c00eb96cb00ec454f00ecefd200ed965b00ee38f400eed7a700ef727e00f0098200f09cc000f12c4000f1b81000f2403900f2c4c800f345c800f3c34600f43d4d00f4b3eb00f5272c00f5971c00f603ca00f66d4100f6d39000f736c300f796e800f7f40c00f84e3e00f8a58b00f8fa0000f94bac00f99a9c00f9e6de00fa308100fa779100fabc1d00fafe3300fb3de100fb7b3400fbb63a00fbef0100fc259700fc5a0900fc8c6400fcbcb700fceb0f00fd177800fd420000fd6ab500fd91a200fdb6d600fdda5c00fdfc4200fe1c9300fe3b5c00fe58aa00fe748800fe8f0200fea82300febff900fed68d00feebeb00ff001f00ff133200ff253100ff362400ff461800ff551500ff632500ff705400ff7caa00ff883000ff92f000ff9cf300ffa64200ffaee400ffb6e400ffbe4800ffc51a00ffcb6000ffd12200ffd66800ffdb3800ffdf9b00ffe39600ffe73000ffea7000ffed5b00ffeff700fff24b00fff45c00fff62e00fff7c800fff92d00fffa6200fffb6d00fffc5100fffd1100fffdb300fffe3900fffea600fffeff00ffff4500ffff7c00ffffa600ffffc500ffffdb00ffffea00fffff400fffffa00fffffd00ffffff00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w147_check: (List.range 588).all (fun i=>get 32 w147 i==z7r 147 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param147: (158*65536^2:Nat)≤823775^2 ∧ (88*158^4*823775:Nat)≤7*65536*98478552661 ∧ (21*88*158^2*823775:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w158:Nat:= 0x700000007000000080000000800000009000000090000000a0000000a0000000b0000000b0000000c0000000d0000000d0000000e0000000f0000000f0000001000000011000000120000001300000014000000150000001600000017000000180000001a0000001b0000001c0000001e0000001f00000021000000220000002400000026000000280000002a0000002c0000002e000000300000003300000035000000380000003a0000003d0000004000000043000000470000004a0000004e0000005100000055000000590000005e00000062000000670000006c00000071000000760000007c00000082000000880000008e000000950000009c000000a3000000ab000000b3000000bb000000c4000000cd000000d6000000e0000000ea000000f5000001000000010c000001180000012500000132000001400000014f0000015e0000016e0000017e0000018f000001a1000001b4000001c8000001dc000001f1000002070000021e000002360000024f0000026900000285000002a1000002be000002dd000002fd0000031f00000341000003660000038b000003b3000003db00000406000004320000046100000491000004c3000004f70000052d00000565000005a0000005dd0000061c0000065e000006a3000006ea0000073400000781000007d2000008250000087c000008d60000093400000995000009fa00000a6300000ad100000b4200000bb800000c3300000cb200000d3600000dbf00000e4e00000ee200000f7b0000101b000010c10000116d0000121f000012d800001398000014600000152f00001605000016e4000017cb000018ba000019b300001ab400001bc000001cd500001df400001f1e0000205200002192000022de00002435000025990000270a0000288800002a1400002bae00002d5700002f0f000030d7000032af00003497000036910000389d00003abb00003cec00003f310000418a000043f80000467c0000491500004bc600004e8f000051700000546a0000577f00005aae00005df900006161000064e60000688900006c4c0000702f000074340000785b00007ca500008113000085a800008a6300008f45000094510000998700009ee90000a4780000aa340000b0210000b63e0000bc8e0000c3110000c9ca0000d0ba0000d7e20000df450000e6e30000eebf0000f6da0000ff37000107d6000110ba000119e50001235900012d17000137220001417c00014c28000157270001627b00016e2700017a2e00018692000193550001a07a0001ae030001bbf40001ca4e0001d9150001e84c0001f7f500020814000218ab000229bd00023b4f00024d6200025ffb0002731c000286ca00029b070002afd70002c53f0002db410002f1e1000309240003210d000339a0000352e100036cd6000387810003a2e70003bf0c0003dbf60003f9a9000418290004377b000457a4000478a800049a8e0004bd590004e110000505b600052b53000551ea000579820005a2200005cbc90005f6850006225700064f4700067d5a0006ac960006dd0200070ea400074182000775a20007ab0c0007e1c5000819d40008534100088e110008ca4c000907f90009471e000987c30009c9f0000a0dab000a52fb000a99e8000ae27b000b2cb9000b78aa000bc658000c15c8000c6703000cba10000d0ef8000d65c2000dbe77000e191e000e75bf000ed462000f3510000f97d0000ffcab001063a90010ccd20011382e0011a5c5001215a0001287c70012fc41001373170013ec51001467f80014e612001566a90015e9c400166f6c0016f7a70017827e00180ff90018a020001932f90019c88d001a60e2001afc01001b99f0001c3ab6001cde5b001d84e6001e2e5c001edac5001f8a2600203c870020f1ed0021aa5e002265e0002324780023e62b0024ab00002572f900263e1d00270c700027ddf50028b2b000298aa6002a65d9002b444d002c2605002d0b02002df347002eded6002fcdb10030bfd80031b54d0032ae100033aa210034a9800035ac2d0036b2270037bb6b0038c7f90039d7cf003aeae9003c0146003d1ae1003e37b7003f57c500407b040041a1700042cb040043f7ba0045278b00465a71004790640048c95d004a0553004b443d004c8614004dcacd004f125d00505cbc0051a9dd0052f9b500544c390055a15c0056f9110058534b0059affd005b0f19005c708f005dd451005f3a500060a27c00620cc4006379180064e7670066579f0067c9b000693d86006ab30f006c2a38006da2ee006f1d1e007098b30072159a007393be0075130a0076936a007814c80079970e007b1a28007c9dfe007e227b007fa78900812d110082b2fd008439360085bfa5008746330088ccc9008a5350008bd9b1008d5fd5008ee5a400906b080091efea009374320094f7c900967a980097fc8900997d84009afd73009c7c41009df9d5009f761a00a0f0fb00a26a6100a3e23700a5586700a6ccde00a83f8500a9b04800ab1f1400ac8bd400adf67500af5ee300b0c50c00b228de00b38a4600b4e93300b6459200b79f5500b8f66900ba4abf00bb9c4700bceaf200be36b200bf7f7800c0c53600c207df00c3476700c483c100c5bce000c6f2ba00c8254500c9547400ca804000cba89e00cccd8500cdeeed00cf0ccf00d0272300d13de200d2510500d3608800d46c6500d5749700d6791900d779e800d8770100d9706100da660400db57eb00dc461200dd307900de172000defa0700dfd92e00e0b49500e18c3e00e2602b00e3305e00e3fcda00e4c5a100e58ab600e64c1d00e709db00e7c3f400e87a6c00e92d4900e9dc8f00ea884600eb307300ebd51b00ec764700ed13fd00edae4400ee452400eed8a500ef68ce00eff5a800f07f3b00f1059100f188b100f208a500f2857700f2ff3000f375d900f3e97c00f45a2400f4c7da00f532a800f59a9a00f5ffb800f6620f00f6c1a900f71e9000f778cf00f7d07100f8258100f8780a00f8c81800f915b400f960eb00f9a9c800f9f05500fa349f00fa76af00fab69100faf45200fb2ffa00fb699700fba13200fbd6d700fc0a9100fc3c6b00fc6c7000fc9aab00fcc72600fcf1ed00fd1b0a00fd428700fd686f00fd8cce00fdafac00fdd11400fdf11000fe0fac00fe2cef00fe48e500fe639700fe7d0e00fe955500feac7500fec27600fed76200feeb4300fefe2000ff100400ff20f600ff30fe00ff402600ff4e7600ff5bf600ff68ad00ff74a300ff7fe100ff8a6d00ff944f00ff9d8f00ffa63300ffae4200ffb5c400ffbcbe00ffc33700ffc93600ffcec000ffd3dc00ffd89000ffdce100ffe0d400ffe47000ffe7b900ffeab500ffed6800ffefd700fff20700fff3fc00fff5bb00fff74700fff8a400fff9d700fffae300fffbcb00fffc9200fffd3d00fffdcd00fffe4600fffeab00fffefd00ffff3f00ffff7400ffff9d00ffffbc00ffffd300ffffe400ffffef00fffff700fffffb00fffffe00ffffff00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w158_check: (List.range 632).all (fun i=>get 32 w158 i==z7r 158 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param158: (170*65536^2:Nat)≤854485^2 ∧ (88*170^4*854485:Nat)≤7*65536*136900435710 ∧ (17*88*170^2*854485:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w170:Nat:= 0x70000000700000008000000080000000900000009000000090000000a0000000a0000000b0000000c0000000c0000000d0000000d0000000e0000000f0000000f000000100000001100000012000000130000001300000014000000150000001600000017000000190000001a0000001b0000001c0000001d0000001f0000002000000022000000230000002500000027000000290000002a0000002c0000002e000000300000003300000035000000370000003a0000003d0000003f0000004200000045000000480000004b0000004f00000052000000560000005a0000005e00000062000000660000006b00000070000000750000007a0000007f000000850000008a00000090000000970000009d000000a4000000ab000000b2000000ba000000c2000000cb000000d3000000dc000000e6000000f0000000fa000001040000010f0000011b0000012700000133000001400000014e0000015c0000016a00000179000001890000019a000001ab000001bc000001cf000001e2000001f60000020b00000220000002370000024e000002660000027f00000299000002b4000002d0000002ee0000030c0000032c0000034c0000036e00000392000003b6000003dc000004040000042d0000045800000484000004b2000004e100000513000005460000057b000005b3000005ec0000062700000665000006a5000006e70000072c00000773000007bd0000080a0000085a000008ac000009020000095a000009b600000a1500000a7800000ade00000b4800000bb500000c2700000c9d00000d1600000d9500000e1800000e9f00000f2b00000fbc00001053000010ef0000119000001237000012e3000013960000144f0000150e000015d5000016a200001776000018510000193400001a1f00001b1200001c0d00001d1100001e1d00001f33000020520000217b000022ae000023eb0000253300002686000027e50000294f00002ac500002c4800002dd700002f740000311e000032d60000349d000036730000385800003a4d00003c5300003e6900004090000042c90000451500004774000049e600004c6c00004f07000051b70000547d0000575900005a4d00005d580000607c000063ba0000671100006a8300006e11000071bb000075820000796700007d6a0000818e000085d200008a3700008ebf0000936a0000983a00009d2f0000a24a0000a78d0000acf80000b28d0000b84d0000be380000c4510000ca980000d10f0000d7b70000de900000e59e0000ece00000f4590000fc09000103f300010c170001147800011d16000125f400012f13000138750001421b00014c070001563c000160ba00016b840001769b0001820200018dbb000199c70001a6290001b2e30001bff60001cd660001db340001e9630001f7f5000206ec0002164c000226150002364c000246f20002580a0002699700027b9c00028e1b0002a1170002b4930002c8920002dd180002f226000307c100031deb000334a800034bfa000363e600037c6f000395980003af640003c9d80003e4f6000400c300041d4300043a780004586800047715000496850004b6bb0004d7ba0004f98900051c2900053fa1000563f4000589270005af3e0005d63e0005fe2c0006270c000650e200067bb50006a7880006d46100070244000731370007613f000792610007c4a20007f80800082c98000862570008994b0008d17a00090ae90009459d0009819d0009beee0009fd97000a3d9c000a7f04000ac1d5000b0614000b4bc9000b92f9000bdba9000c25e2000c71a8000cbf01000d0df5000d5e8a000db0c6000e04af000e5a4b000eb1a2000f0aba000f6599000fc245001020c6001081220010e35f001147840011ad98001215a000127fa40012ebab001359ba0013c9d800143c0c0014b05c001526cf00159f6b00161a370016973800171676001797f600181bbf0018a1d600192a420019b50a001a4232001ad1c1001b63bc001bf82a001c8f10001d2873001dc45a001e62c8001f03c4001fa75200204d780020f63b0021a19e00224fa70023005b0023b3bc002469d00025229b0025de2000269c6200275d660028212e0028e7be0029b118002a7d40002b4c37002c1dff002cf29b002dca0d002ea456002f81760030617100314445003229f40033127e0033fde30034ec230035dd3d0036d1300037c7fc0038c19e0039be16003abd60003bbf7c003cc466003dcc1b003ed699003fe3db0040f3dd0042069c00431c140044343e00454f1600466c9700478cba0048af790049d4cf004afcb3004c271e004d540a004e836e004fb5420050e97d00522016005359050054943f0055d1ba0057116c0058534b0059974c005add62005c2583005d6fa3005ebbb6006009ae0061597f0062ab1b0063fe76006553820066aa2f0068027100695c38006ab776006c141b006d7218006ed15d007031db007193810072f63f00745a040075bec00077246200788ad80079f211007b59fc007cc288007e2ba1007f95370080ff38008269910083d43000853f030086a9f8008814fb00897ffb008aeae5008c55a6008dc02c008f2a640090943c0091fda1009366800094cec80096366500979d4500990356009a6886009bccc3009d2ffa009e921a009ff31100a152ce00a2b13f00a40e5300a569f900a6c41f00a81cb600a973ad00aac8f400ac1c7a00ad6e3100aebe0700b00bef00b157da00b2a1b700b3e97a00b52f1400b6727700b7b39600b8f26300ba2ed200bb68d700bca06400bdd56e00bf07e900c037cb00c1650800c28f9700c3b76c00c4dc7e00c5fec400c71e3500c83ac800c9547400ca6b3300cb7efc00cc8fc800cd9d9100cea85000cfafff00d0b49900d1b61800d2b47700d3afb200d4a7c500d59cac00d68e6300d77ce800d8683800d9505100da353000db16d500dbf53d00dcd06900dda85700de7d0700df4e7a00e01cb000e0e7a900e1af6800e273ec00e3353900e3f35000e4ae3300e565e500e61a6900e6cbc200e779f300e8250100e8ccef00e971c200ea137d00eab22700eb4dc300ebe65600ec7be700ed0e7b00ed9e1800ee2ac300eeb48400ef3b5f00efbf5d00f0408300f0bed900f13a6600f1b33000f2294000f29c9d00f30d4e00f37b5b00f3e6cc00f44faa00f4b5fb00f519c900f57b1b00f5d9fb00f6367000f6908300f6e83d00f73da600f790c700f7e1a800f8305300f87cd100f8c72a00f90f6700f9559200f999b200f9dbd200fa1bfa00fa5a3200fa968500fad0fb00fb099c00fb407300fb758800fba8e300fbda8e00fc0a9100fc38f600fc65c500fc910700fcbac400fce30500fd09d400fd2f3700fd533800fd75e000fd973600fdb74300fdd61000fdf3a300fe100600fe2b4000fe455900fe5e5a00fe764900fe8d2f00fea31200feb7fc00fecbf200fedefd00fef12300ff026c00ff12df00ff228200ff315c00ff3f7500ff4cd200ff597b00ff657500ff70c700ff7b7700ff858c00ff8f0b00ff97fa00ffa05e00ffa83e00ffafa000ffb68700ffbcfa00ffc2ff00ffc89900ffcdce00ffd2a300ffd71d00ffdb3f00ffdf1000ffe29200ffe5ca00ffe8bd00ffeb6f00ffede300fff01c00fff22000fff3f100fff59300fff70900fff85600fff97d00fffa8200fffb6700fffc2f00fffcdc00fffd7100fffdf000fffe5c00fffeb600ffff0100ffff3f00ffff7000ffff9700ffffb600ffffcd00ffffdf00ffffeb00fffff300fffff900fffffc00fffffe00ffffff00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w170_check: (List.range 680).all (fun i=>get 32 w170 i==z7r 170 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param170: (182*65536^2:Nat)≤884129^2 ∧ (88*182^4*884129:Nat)≤7*65536*186082653079 ∧ (14*88*182^2*884129:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w182:Nat:= 0x70000000700000008000000080000000800000009000000090000000a0000000a0000000b0000000b0000000c0000000c0000000d0000000d0000000e0000000f0000000f00000010000000110000001100000012000000130000001400000015000000160000001700000018000000190000001a0000001b0000001c0000001d0000001f000000200000002100000023000000240000002600000027000000290000002b0000002d0000002f000000310000003300000035000000370000003a0000003c0000003e0000004100000044000000470000004a0000004d0000005000000053000000570000005a0000005e00000062000000660000006a0000006f00000073000000780000007d00000082000000870000008d00000092000000980000009e000000a5000000ab000000b2000000ba000000c1000000c9000000d1000000d9000000e2000000eb000000f4000000fe00000108000001120000011d0000012800000134000001400000014d0000015a00000167000001750000018400000193000001a3000001b3000001c4000001d5000001e7000001fa0000020e00000222000002370000024d000002630000027a00000292000002ab000002c5000002e0000002fc0000031900000337000003560000037600000397000003ba000003dd00000402000004280000045000000479000004a4000004cf000004fd0000052c0000055d0000058f000005c3000005fa000006310000066b000006a7000006e50000072500000768000007ac000007f30000083c00000888000008d7000009280000097c000009d300000a2c00000a8900000ae900000b4c00000bb300000c1d00000c8a00000cfb00000d7000000de900000e6600000ee700000f6c00000ff60000108400001117000011ae0000124b000012ed0000139400001441000014f3000015ab000016690000172d000017f7000018c80000199f00001a7e00001b6400001c5100001d4500001e4100001f46000020520000216700002285000023ac000024dc0000261500002759000028a6000029fe00002b6100002cce00002e4700002fcc0000315c000032f9000034a2000036590000381d000039ee00003bce00003dbd00003fba000041c7000043e3000046100000484e00004a9c00004cfd00004f6f000051f40000548c00005738000059f900005ccd00005fb8000062b8000065ce000068fc00006c4100006f9f00007316000076a600007a5100007e17000081f8000085f600008a1100008e4b000092a30000971a00009bb20000a06b0000a5470000aa450000af670000b4ae0000ba1a0000bfad0000c5680000cb4c0000d1590000d7910000ddf40000e4850000eb430000f2310000f94f0001009e0001082000010fd6000117c100011fe30001283c000130cf0001399c000142a500014beb0001557000015f350001693d0001738700017e17000188ed0001940b00019f730001ab270001b7280001c3780001d01a0001dd0d0001ea560001f7f5000205ed0002143f000222ed000231fb00024168000251390002616f0002720c00028312000294840002a6640002b8b50002cb790002deb10002f2620003068d00031b350003305d0003460700035c36000372ed00038a2e0003a1fc0003ba5b0003d34d0003ecd6000406f7000421b500043d1300045912000475b8000493070004b1020004cfad0004ef0c00050f2000052fef0005517c000573ca000596dd0005bab80005df60000604d800062b240006524800067a470006a3270006ccea0006f7950007232c00074fb400077d2f0007aba40007db1500080b8800083d0100086f840008a3150008d7ba00090d760009444f00097c490009b5690009efb4000a2b2d000a67db000aa5c2000ae4e6000b254e000b66fd000ba9f9000bee47000c33eb000c7aec000cc34d000d0d15000d5848000da4ec000df306000e429a000e93af000ee64a000f3a6f000f9025000fe7700010405600109adc0010f707001154de0011b464001215a0001278970012dd4e001343cb0013ac130014162b001482180014efe000155f880015d1150016448d0016b9f4001731500017aaa5001825fa0018a352001922b40019a423001a27a5001aad3e001b34f3001bbec9001c4ac5001cd8ea001d693f001dfbc6001e9084001f277e001fc0b700205c340020f9f800219a0800223c660022e1180023881f002431800024dd3e00258b5c00263bdd0026eec40027a41300285bce002915f60029d28e002a9198002b5316002c1709002cdd74002da658002e71b5002f3f8e00300fe30030e2b50031b80400328fd100336a1c003446e40035262a003607ec0036ec2b0037d2e50038bc1a0039a7c7003a95eb003b8684003c7991003d6f0e003e66fa003f615100405e1100415d3700425ebd004362a2004468e10045717500467c5a0047898c004899040049aabf004abeb5004bd4e2004ced40004e07c7004f24720050433900516415005286ff0053abef0054d2de0055fbc2005726940058534b005981de005ab244005be473005d1862005e4e06005f85560060be470061f8ce006334e1006472740065b17d0066f1ef006833bf006976e1006abb49006c00ea006d47b8006e8fa6006fd8a7007122ae00726dae0073b99a00750663007653fc0077a2580078f167007a411d007b916a007ce241007e3392007f85500080d76c008229d600837c800084cf5b00862259008775690088c87e008a1b87008b6e77008cc13d008e13ca008f66100090b7ff0092098900935a9d0094ab2d0095fb2a00974a850098992f0099e71a009b3435009c8074009dcbc6009f161e00a05f6e00a1a7a600a2eeb900a4349900a5793800a6bc8800a7fe7c00a93f0600aa7e1800abbba700acf7a500ae320500af6abb00b0a1bb00b1d6f800b30a6600b43bfa00b56ba900b6996700b7c52a00b8eee600ba169100bb3c2100bc5f8c00bd80c800be9fcb00bfbc8d00c0d70500c1ef2a00c304f300c4185800c5295200c637d900c743e600c84d7100c9547400ca58e900cb5aca00cc5a1000cd56b600ce50b600cf480d00d03cb400d12ea900d21de500d30a6700d3f42a00d4db2a00d5bf6600d6a0d900d77f8300d85b6000d9346e00da0aad00dade1b00dbaeb700dc7c7f00dd477400de0f9500ded4e200df975c00e0570300e113d700e1cdd900e2850c00e3396f00e3eb0600e499d100e545d400e5ef0f00e6958600e7393c00e7da3400e8787000e913f400e9acc300ea42e200ead65500eb671e00ebf54300ec80c900ed09b200ed900600ee13c700ee94fc00ef13a900ef8fd400f0098200f080ba00f0f57f00f167da00f1d7ce00f2456300f2b09e00f3198700f3802200f3e47700f4468c00f4a66700f5041000f55f8d00f5b8e500f6101f00f6654100f6b85300f7095c00f7586200f7a56e00f7f08500f839b000f880f500f8c65c00f909ec00f94bac00f98ba400f9c9da00fa065700fa412100fa7a4000fab1bb00fae79a00fb1be300fb4e9e00fb7fd300fbaf8800fbddc500fc0a9100fc35f300fc5ff300fc889700fcafe700fcd5e900fcfaa500fd1e2200fd406600fd617900fd816100fda02500fdbdcc00fdda5c00fdf5dd00fe105400fe29c800fe424100fe59c300fe705600fe85ff00fe9ac500feaeae00fec1c100fed40200fee57800fef62a00ff061c00ff155400ff23d800ff31ae00ff3eda00ff4b6300ff574e00ff629f00ff6d5d00ff778c00ff813000ff8a5000ff92f000ff9b1400ffa2c200ffa9fd00ffb0cb00ffb73000ffbd2f00ffc2ce00ffc81000ffccf900ffd18e00ffd5d200ffd9c900ffdd7700ffe0df00ffe40500ffe6ec00ffe99800ffec0c00ffee4b00fff05800fff23600fff3e700fff57000fff6d200fff81000fff92d00fffa2a00fffb0b00fffbd200fffc8000fffd1800fffd9c00fffe0d00fffe6e00fffec000ffff0500ffff3e00ffff6d00ffff9200ffffb000ffffc800ffffd900ffffe600fffff000fffff600fffffb00fffffd00ffffff00ffffff00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w182_check: (List.range 728).all (fun i=>get 32 w182 i==z7r 182 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param182: (195*65536^2:Nat)≤915161^2 ∧ (88*195^4*915161:Nat)≤7*65536*253828656541 ∧ (12*88*195^2*915161:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w195:Nat:= 0x70000000700000008000000080000000800000009000000090000000a0000000a0000000a0000000b0000000b0000000c0000000c0000000d0000000d0000000e0000000f0000000f0000001000000010000000110000001200000013000000130000001400000015000000160000001700000018000000190000001a0000001b0000001c0000001d0000001e0000001f000000210000002200000023000000250000002600000028000000290000002b0000002d0000002f00000030000000320000003400000036000000390000003b0000003d000000400000004200000045000000470000004a0000004d0000005000000053000000560000005a0000005d0000006100000064000000680000006c0000007000000075000000790000007e00000083000000870000008d00000092000000970000009d000000a3000000a9000000b0000000b6000000bd000000c4000000cb000000d3000000db000000e3000000eb000000f4000000fd00000107000001100000011a000001250000012f0000013b00000146000001520000015e0000016b000001780000018600000194000001a3000001b2000001c2000001d2000001e3000001f400000206000002180000022c0000023f00000254000002690000027f00000296000002ad000002c5000002df000002f8000003130000032f0000034b0000036900000388000003a7000003c8000003e90000040c00000430000004550000047c000004a4000004cc000004f700000523000005500000057e000005ae000005e000000613000006480000067f000006b8000006f20000072e0000076c000007ac000007ee0000083300000879000008c20000090d0000095a000009aa000009fc00000a5100000aa900000b0300000b6100000bc100000c2400000c8a00000cf400000d6000000dd100000e4400000ebb00000f3600000fb500001037000010be00001149000011d80000126b000013030000139f00001441000014e70000159200001642000016f8000017b3000018730000193a00001a0600001ad900001bb200001c9100001d7700001e6400001f5700002052000021550000225e000023700000248a000025ac000026d6000028090000294600002a8b00002bd900002d3200002e940000300000003177000032f9000034860000361e000037c10000397100003b2d00003cf500003eca000040ad0000429d0000449b000046a7000048c200004aec00004d2600004f6f000051c900005433000056ae0000593b00005bd900005e8b0000614f000064260000671100006a1100006d250000704e0000738e000076e400007a5100007dd60000817200008528000088f600008cdf000090e2000095010000993b00009d920000a2060000a6980000ab490000b0190000b5090000ba1a0000bf4d0000c4a20000ca1b0000cfb80000d5790000db610000e16f0000e7a50000ee030000f48b0000fb3d0001021a000109240001105b000117c100011f560001271c00012f130001373d00013f9b0001482e000150f7000159f70001633000016ca3000176510001803c00018a64000194cc00019f730001aa5d0001b58a0001c0fc0001ccb30001d8b30001e4fb0001f18f0001fe6f00020b9c00021919000226e8000235090002437e0002524b0002616f000270ed000280c7000290fe0002a1950002b28d0002c3e90002d5aa0002e7d30002fa6500030d62000320cd000334a8000348f400035db5000372ed0003889d00039ec80003b5700003cc980003e4420003fc710004152700042e66000448320004628c00047d78000498f80004b50f0004d1bf0004ef0c00050cf700052b8500054ab700056a9100058b160005ac480005ce2b0005f0c2000614100006381800065cdd000682620006a8ab0006cfbb0006f7950007203d000749b60007740300079f280007cb290007f808000825ca00085472000884040008b4830008e5f30009185800094bb50009800f0009b5690009ebc7000a232d000a5b9f000a9521000acfb6000b0b64000b482d000b8616000bc522000c0557000c46b8000c8949000ccd0f000d120d000d5848000d9fc5000de886000e3291000e7dea000eca95000f1897000f67f3000fb8af00100acd00105e540010b346001109a9001161810011bad2001215a0001271f00012cfc600132f27001390170013f299001456b30014bc69001523bf00158cb90015f75b001663ab0016d1ab001741600017b2ce001825fa00189ae70019119a00198a16001a045f001a807a001afe69001b7e32001bffd8001c835e001d08c8001d901a001e1958001ea484001f31a3001fc0b7002051c40020e4cd002179d5002210e00022a9f0002345070023e22a0024815a0025229b0025c5ee00266b56002712d60027bc6f00286824002915f60029c5e8002a77fb002b2c30002be28a002c9b0a002d55b1002e127f002ed176002f9297003055e300311b590031e2fa0032acc7003378c0003446e4003517330035e9ae0036be520037952000386e1700394936003a267a003b05e4003be771003ccb20003db0ee003e98da003f82e100406f0100415d3700424d7f00433fd80044343e00452aad0046232200471d9800481a0c0049187a004a18dd004b1b30004c1f70004d2595004e2d9c004f377f00504339005150c3005260170053713000548406005598940056aed20057c6ba0058e0440059fb69005b1821005c3665005d562d005e7770005f9a260060be470061e3ca00630aa6006432d200655c46006686f70067b2dd0068dfec006a0e1d006b3d65006c6db9006d9f0f006ed15d00700499007138b800726dae0073a3720074d9f8007611340077491c007881a40079bac1007af467007c2e8b007d6920007ea41c007fdf7100811b15008256fa008393160084cf5b00860bbf00874833008884ad0089c120008afd80008c39c0008d75d4008eb1b0008fed480091288f0092637800939df80094d8020096118b00974a85009882e60099baa0009af1a7009c27f1009d5d70009e921a009fc5e200a0f8bd00a22a9e00a35b7c00a48b4a00a5b9fd00a6e78a00a813e600a93f0600aa68df00ab916700acb89300adde5900af02af00b0258a00b146e100b266aa00b384db00b4a16b00b5bc5100b6d58400b7ecfb00b902ac00ba169100bb28a000bc38d100bd471c00be537a00bf5de300c0664f00c16cb900c2711700c3736500c4739b00c571b400c66da800c7677300c85f0e00c9547400ca47a100cb388e00cc273700cd139800cdfdac00cee57000cfcade00d0adf400d18eae00d26d0900d3490200d4229500d4f9c100d5ce8300d6a0d900d770c100d83e3800d9093e00d9d1d200da97f100db5b9c00dc1cd100dcdb9000dd97d800de51aa00df090500dfbdea00e0705a00e1205400e1cdd900e278ec00e3218c00e3c7bb00e46b7a00e50ccd00e5abb300e6482f00e6e24400e779f300e80f4000e8a22c00e932bb00e9c0ef00ea4ccc00ead65500eb5d8c00ebe27600ec651700ece57100ed638900eddf6200ee590100eed06a00ef45a100efb8aa00f0298a00f0984600f104e200f16f6300f1d7ce00f23e2800f2a27500f304bb00f364ff00f3c34600f41f9500f479f200f4d26200f528eb00f57d9200f5d05c00f6215000f6707300f6bdca00f7095c00f7532e00f79b4500f7e1a800f8265d00f8696900f8aad200f8ea9f00f928d400f9657900f9a09200f9da2600fa123b00fa48d700fa7e0000fab1bb00fae40f00fb150100fb449800fb72da00fb9fcb00fbcb7300fbf5d700fc1efd00fc46ea00fc6da500fc933400fcb79b00fcdae200fcfd0d00fd1e2200fd3e2700fd5d2100fd7b1700fd980d00fdb40900fdcf1000fde92800fe025700fe1aa100fe320c00fe489d00fe5e5a00fe734600fe876800fe9ac500fead6100febf4200fed06c00fee0e400fef0af00feffd100ff0e5000ff1c3000ff297500ff362400ff424200ff4dd200ff58d900ff635b00ff6d5d00ff76e200ff7fef00ff888800ff90b000ff986b00ff9fbe00ffa6ab00ffad3800ffb36600ffb93a00ffbeb800ffc3e200ffc8bc00ffcd4a00ffd18e00ffd58c00ffd94600ffdcc000ffdffd00ffe30000ffe5ca00ffe86000ffeac400ffecf800ffeeff00fff0dc00fff29000fff41e00fff58900fff6d200fff7fc00fff90900fff9fa00fffad200fffb9200fffc3d00fffcd400fffd5800fffdcb00fffe2f00fffe8500fffecf00ffff0d00ffff4100ffff6d00ffff9000ffffad00ffffc300ffffd500ffffe200ffffec00fffff400fffff900fffffc00fffffe00ffffff00ffffff00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w195_check: (List.range 780).all (fun i=>get 32 w195 i==z7r 195 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param195: (210*65536^2:Nat)≤949707^2 ∧ (88*210^4*949707:Nat)≤7*65536*354300299550 ∧ (10*88*210^2*949707:Nat)≤35*D*65536:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def w210:Nat:= 0x7000000070000000800000008000000080000000900000009000000090000000a0000000a0000000b0000000b0000000b0000000c0000000c0000000d0000000d0000000e0000000e0000000f00000010000000100000001100000011000000120000001300000013000000140000001500000016000000170000001800000018000000190000001a0000001b0000001c0000001d0000001f00000020000000210000002200000023000000250000002600000027000000290000002a0000002c0000002e0000002f00000031000000330000003500000037000000390000003b0000003d0000003f000000410000004400000046000000490000004b0000004e0000005100000054000000570000005a0000005d0000006100000064000000680000006b0000006f00000073000000770000007b0000008000000084000000890000008e00000093000000980000009d000000a3000000a8000000ae000000b4000000bb000000c1000000c8000000cf000000d6000000dd000000e5000000ed000000f5000000fd000001060000010f00000118000001220000012c00000136000001400000014b00000156000001620000016e0000017a0000018700000194000001a2000001b0000001be000001cd000001dc000001ec000001fd0000020e0000021f0000023100000244000002570000026b0000027f00000294000002aa000002c0000002d7000002ef00000308000003210000033b00000356000003720000038e000003ac000003ca000003e90000040a0000042b0000044d0000047100000495000004bb000004e100000509000005320000055d00000588000005b5000005e4000006130000064500000677000006ab000006e100000718000007510000078c000007c8000008060000084600000888000008cc000009120000095a000009a4000009f000000a3f00000a9000000ae300000b3800000b9000000beb00000c4800000ca800000d0b00000d7000000dd900000e4400000eb300000f2400000f99000010120000108e0000110d0000119000001216000012a10000132f000013c100001458000014f30000159200001635000016dd0000178a0000183c000018f2000019ae00001a6f00001b3500001c0100001cd200001da900001e8600001f69000020520000214200002238000023350000243900002543000026550000276f00002890000029b900002ae900002c2200002d6400002eae000030000000315c000032c100003430000035a80000372a000038b600003a4d00003bef00003d9b00003f5300004116000042e5000044c0000046a70000489b00004a9c00004caa00004ec6000050f0000053280000556e000057c400005a2800005c9c00005f21000061b50000645b00006711000069d900006cb300006f9f0000729e000075b0000078d600007c1000007f5f000082c20000863b000089ca00008d700000912d00009501000098ed00009cf10000a10f0000a5470000a9980000ae050000b28d0000b7310000bbf20000c0d00000c5cb0000cae60000d0200000d5790000daf30000e08f0000e64d0000ec2d0000f2310000f8590000fea60001051900010bb3000112740001195d0001206f000127ac00012f13000136a600013e660001465300014e6f000156ba00015f35000167e2000170c2000179d50001831c00018c9a0001964d0001a0390001aa5d0001b4bb0001bf550001ca2b0001d53e0001e0900001ec220001f7f50002040b0002106400021d03000229e8000237140002448a0002524b0002605700026eb100027d5900028c5200029b9d0002ab3c0002bb2f0002cb790002dc1a0002ed160002fe6d0003102100032234000334a80003477d00035ab700036e570003825e000396ce0003abaa0003c0f40003d6ac0003ecd60004037200041a840004320d00044a0f0004628c00047b87000495010004aefd0004c97d0004e4830005001100051c29000538cf00055604000573ca000592240005b1140005d09e0005f0c200061184000632e6000654eb0006779600069ae80006bee50006e38e000708e800072ef4000755b600077d2f0007a5640007ce560007f8080008227e00084db9000879be0008a68f0008d42f000902a1000931e700096206000992ff0009c4d70009f790000a2b2d000a5fb2000a9521000acb7e000b02cc000b3b0e000b7448000bae7c000be9ae000c25e2000c631a000ca15a000ce0a5000d20ff000d626b000da4ec000de886000e2d3c000e7312000eba0b000f022a000f4b73000f95ea000fe19100102e6d00107c800010cbcf00111c5d00116e2c0011c142001215a000126b4b0012c24700131a960013743c0013cf3c00142b9b0014895b0014e87f0015490c0015ab0500160e6d001673470016d997001741600017aaa50018156b001881b30018ef8100195ed90019cfbe001a4232001ab639001b2bd6001ba30c001c1bde001c964f001d1262001d901a001e0f7a001e9084001f133b001f97a200201dbc0020a58b00212f110021ba510022474e0022d60a002366870023f8c800248ccd0025229b0025ba32002653940026eec400278bc300282a930028cb3500296dab002a11f6002ab818002b6012002c09e5002cb592002d631b002e127f002ec3c0002f76de00302bdb0030e2b500319b6f003256070033127e0033d0d50034910a0035531e003617100036dce00037a48d00386e170039397d003a06bd003ad5d6003ba6c8003c7991003d4e2f003e24a1003efce4003fd6f80040b2da0041908700426ffe0043513c0044343e004519020045ff840046e7c10047d1b70048bd620049aabf004a99c9004b8a7d004c7cd8004d70d4004e666e004f5da20050566a005150c300524ca600534a11005448fc0055496400564b4200574e910058534b0059596b005a60eb005b69c3005c73ef005d7f68005e8c27005f9a260060a95d0061b9c60062cb5a0063de120064f1e5006606ce00671cc4006833bf00694bb9006a64a8006b7e85006c9948006db4e8006ed15d006feea000710ca600722b6800734add00746afc00758bbb0076ad130077cefa0078f167007a1451007b37ae007c5b75007d7f9d007ea41c007fc8e80080edf900821344008338c000845e63008584230086a9f80087cfd50088f5b3008a1b87008b4148008c66eb008d8c66008eb1b0008fd6c00090fb8a0092200500934428009467e800958b3c0096ae1b0097d0790098f24e009a1390009b3435009c5434009d7384009e921a009fafee00a0ccf600a1e92800a3047c00a41ee900a5386600a650e900a7686900a87edf00a9944100aaa88600abbba700accd9b00adde5900aeedd900affc1400b1090200b2149900b31ed400b427aa00b52f1400b6350b00b7398600b83c8100b93df200ba3dd500bb3c2100bc38d100bd33de00be2d4200bf24f700c01af700c10f3c00c201c100c2f28100c3e17500c4ce9a00c5b9e900c6a35e00c78af500c870a800c9547400ca365500cb164600cbf44400ccd04b00cdaa5700ce826500cf587200d02c7a00d0fe7c00d1ce7400d29c6000d3683d00d4320800d4f9c100d5bf6600d682f300d7446800d803c400d8c10400d97c2900da353000daec1a00dba0e500dc539100dd041d00ddb28a00de5ed800df090500dfb11300e0570300e0fad300e19c8500e23c1b00e2d99400e374f100e40e3500e4a55f00e53a7200e5cd6f00e65e5800e6ed2e00e779f300e804aa00e88d5400e913f400e9988b00ea1b1d00ea9bac00eb1a3a00eb96cb00ec116000ec89fe00ed00a600ed755d00ede82500ee590100eec7f500ef350400efa03200f0098200f070f900f0d69900f13a6600f19c6500f1fc9800f25b0500f2b7af00f3129b00f36bcb00f3c34600f4190d00f46d2800f4bf9800f5106300f55f8d00f5ad1b00f5f91100f6437300f68c4700f6d39000f7195300f75d9500f7a05b00f7e1a800f8218300f85fef00f89cf100f8d88e00f912cb00f94bac00f9833600f9b96e00f9ee5900fa21fc00fa545a00fa857a00fab55f00fae40f00fb118e00fb3de100fb690d00fb931600fbbc0100fbe3d300fc0a9100fc303f00fc54e200fc787f00fc9b1a00fcbcb700fcdd5c00fcfd0d00fd1bce00fd39a400fd569400fd72a200fd8dd200fda82900fdc1ab00fdda5c00fdf24100fe095f00fe1fb800fe355300fe4a3200fe5e5a00fe71ce00fe849400fe96af00fea82300feb8f500fec92700fed8be00fee7be00fef62a00ff040600ff115700ff1e1f00ff2a6200ff362400ff416900ff4c3300ff568700ff606800ff69d800ff72dd00ff7b7700ff83ac00ff8b7e00ff92f000ff9a0500ffa0c100ffa72600ffad3800ffb2f800ffb86b00ffbd9200ffc27100ffc70a00ffcb6000ffcf7500ffd34c00ffd6e800ffda4b00ffdd7700ffe06f00ffe33400ffe5ca00ffe83300ffea7000ffec8300ffee6f00fff03600fff1da00fff35c00fff4be00fff60200fff72a00fff83800fff92d00fffa0a00fffad200fffb8500fffc2600fffcb500fffd3400fffda400fffe0600fffe5c00fffea600fffee600ffff1d00ffff4b00ffff7200ffff9200ffffad00ffffc200ffffd300ffffe000ffffea00fffff100fffff700fffffa00fffffd00fffffe00ffffff00ffffff00ffffff00ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w210_check: (List.range 840).all (fun i=>get 32 w210 i==z7r 210 (i+1))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem param210: (225*65536^2:Nat)≤983041^2 ∧ (88*225^4*983041:Nat)≤7*65536*483288438055 ∧ (8*88*225^2*983041:Nat)≤35*D*65536:= by decide +kernel
end Z2u
namespace Z2w
open Z2r Z2u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sineMono: (List.range 256).all (fun j=>decide (get 32 z76 j≤ get 32 z76 (j+1)))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hMono: (List.range 1024).all (fun j=>decide (get 32 z8a j≤ get 32 z8a (j+1)))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sineBound: (List.range 257).all (fun j=>decide (get 32 z76 j≤ Q))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hBound: (List.range 1025).all (fun j=>decide (get 32 z8a j≤8*Q))=true:= by decide +kernel
theorem hZero: get 32 z8a 0=0:= by decide
theorem sineZero: get 32 z76 0=0:= by decide
end Z2w
namespace Z11
open Real Finset Z2r
lemma floor_le (n d:ℕ) (hd:0<d): ((n/d:ℕ):ℝ)≤(n:ℝ)/d:= by
  apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast Nat.div_mul_le_self n d
lemma ceil_le_nat (n d m:ℕ) (hd:0<d) (h:n ≤ m*d): cd n d ≤ m:= by
  unfold cd
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul]
  omega
lemma ceil_ge_nat (n d:ℕ) (hd:0<d): n≤ cd n d*d:= by
  unfold cd
  have h:=Nat.mod_add_div (n+d-1) d
  have hh:=Nat.mod_lt (n+d-1) hd
  rw [Nat.mul_comm d] at h
  omega
lemma ceil_ge (n d:ℕ) (hd:0<d): (n:ℝ)/d≤(cd n d:ℝ):= by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast ceil_ge_nat n d hd
lemma QWpos: 0<QW:= by decide
lemma Epos: 0<E:= by decide
lemma floor_sq (q a: ℕ) (hq:0<q): ((a*a/q:ℕ):ℝ)/q≤((a:ℝ)/q)^2:= by
  have h:=floor_le (a*a) q hq
  have hq': (0:ℝ)<q:= by exact_mod_cast hq
  apply (div_le_iff₀ hq').mpr
  have he: ((a:ℝ)/q)^2*q=(a:ℝ)^2/q:= by field_simp <;> ring
  rw [he]
  push_cast at h
  simpa [pow_two] using h
lemma ceil_sq (q a:ℕ) (hq:0<q): ((a:ℝ)/q)^2≤(cd (a*a) q:ℝ)/q:= by
  have h:=ceil_ge (a*a) q hq
  have hq': (0:ℝ)<q:= by exact_mod_cast hq
  apply (le_div_iff₀ hq').mpr
  have he: ((a:ℝ)/q)^2*q=(a:ℝ)^2/q:= by field_simp <;> ring
  rw [he]
  push_cast at h
  simpa [pow_two] using h
lemma fold_square_lower (q a n:ℕ) (v:ℝ) (hq:0<q) (hv:0≤ v) (h:(a:ℝ)/q≤ v):
    (((List.range n).foldl (fun x _=>x*x/q) a:ℕ):ℝ)/q≤ v^(2^n):= by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [List.range_succ,List.foldl_append]; simp only [List.foldl_cons,List.foldl_nil]
    apply (floor_sq q _ hq).trans
    rw [pow_succ (2:ℕ),pow_mul]
    exact pow_le_pow_left₀ (by positivity) ih 2
lemma fold_square_upper (q a n:ℕ) (v:ℝ) (hq:0<q) (hv:0≤ v) (h:v≤(a:ℝ)/q):
    v^(2^n)≤(((List.range n).foldl (fun x _=>cd (x*x) q) a:ℕ):ℝ)/q:= by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [List.range_succ,List.foldl_append]; simp only [List.foldl_cons,List.foldl_nil]
    rw [pow_succ (2:ℕ),pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (ceil_sq q _ hq)
lemma expUpper_sound (s:ℕ): Real.exp (-(s:ℝ)/(2*Q))≤(expUpper s:ℝ)/E:= by
  let x:ℝ:= (s:ℝ)/(2*Q*65536)
  let a:ℕ:= cd (E*(2*Q*65536)) (2*Q*65536+s)
  have hx: 0≤ x:= by dsimp[x]; positivity
  have hE: (0:ℝ)<E:= by positivity
  have hden: 0<2*Q*65536+s:= by positivity
  have hc:= ceil_ge (E*(2*Q*65536)) (2*Q*65536+s) hden
  have hrec: 1/(1+x)≤(a:ℝ)/E:= by
    apply (le_div_iff₀ hE).mpr
    have hh: (1/(1+x))*(E:ℝ)=((E*(2*Q*65536):ℕ):ℝ)/((2*Q*65536+s:ℕ):ℝ):= by
      dsimp[x]
      push_cast
      field_simp
    rw [hh]
    exact hc
  have he: Real.exp (-x)≤1/(1+x):= by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp x])
  have hp:=fold_square_upper E a 16 (Real.exp (-x)) Epos (Real.exp_nonneg _) (he.trans hrec)
  rw [←Real.exp_nat_mul] at hp
  have hx': ((2^16:ℕ):ℝ)*(-x)=-(s:ℝ)/(2*Q):= by dsimp[x]; norm_num[Q,D]; ring
  rw [hx'] at hp
  exact hp
end Z11
namespace Z2n
open Real Finset Z2r Z11
noncomputable section
lemma clamp_sub (a b q:ℕ) (hq:0<q) (v:ℝ) (hv:0≤ v) (h:(a:ℝ)/q-b/q≤ v):
    ((a-b:ℕ):ℝ)/q≤ v:= by
  by_cases hab:b≤ a
  · rw [Nat.cast_sub hab,sub_div]; exact h
  · rw [Nat.sub_eq_zero_of_le (by omega)]; simpa using hv
set_option maxRecDepth 10000 in
set_option maxHeartbeats 500000 in
lemma seed_sound (j:ℕ) (hj:j≤256):
    let t:=Real.pi*(j:ℝ)/(512*16)
    let lo:=QS*3141592*j/(1000000*512*16)
    let hi:=cd (QS*3141593*j) (1000000*512*16)
    ((lo-cd (hi^3) (6*QS^2):ℕ):ℝ)/QS≤ Real.sin t ∧
    ((QS-cd (hi^2) (2*QS):ℕ):ℝ)/QS≤ Real.cos t:= by
  dsimp only
  let t:=Real.pi*(j:ℝ)/(512*16)
  let lo:=QS*3141592*j/(1000000*512*16)
  let hi:=cd (QS*3141593*j) (1000000*512*16)
  change ((lo-cd (hi^3) (6*QS^2):ℕ):ℝ)/QS≤ Real.sin t ∧
    ((QS-cd (hi^2) (2*QS):ℕ):ℝ)/QS≤ Real.cos t
  have hQ:(0:ℝ)<QS:=by positivity
  have ht:0≤ t:=by dsimp[t]; positivity
  have hjR:(j:ℝ)≤256:=by exact_mod_cast hj
  have ht':t≤ Real.pi/2:= by
    have hh:=mul_le_mul_of_nonneg_left hjR Real.pi_pos.le
    dsimp[t]; linarith only [hh,Real.pi_pos]
  have hlo: (lo:ℝ)/QS≤ t:= by
    have h:=floor_le (QS*3141592*j) (1000000*512*16) (by decide)
    have h': (lo:ℝ)≤(QS:ℝ)*3141592*(j:ℝ)/(1000000*512*16):= by exact_mod_cast h
    apply (div_le_iff₀ hQ).mpr
    apply h'.trans
    have hp:=mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (show 0≤(j:ℝ)*(QS:ℝ)/(512*16) by positivity)
    dsimp[t]
    nlinarith only [hp]
  have hhi: t≤(hi:ℝ)/QS:= by
    have h:=ceil_ge (QS*3141593*j) (1000000*512*16) (by decide)
    have h': (QS:ℝ)*3141593*(j:ℝ)/(1000000*512*16)≤(hi:ℝ):= by exact_mod_cast h
    apply (le_div_iff₀ hQ).mpr
    apply le_trans _ h'
    have hp:=mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (show 0≤(j:ℝ)*(QS:ℝ)/(512*16) by positivity)
    dsimp[t]
    nlinarith only [hp]
  have hsin: 0≤ Real.sin t:= Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])
  have hcos: 0≤ Real.cos t:= Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],ht'⟩
  have hcub: t^3/6≤((cd (hi^3) (6*QS^2):ℕ):ℝ)/QS:= by
    have h:=ceil_ge (hi^3) (6*QS^2) (by decide)
    have h': (hi:ℝ)^3/(6*(QS:ℝ)^2)≤ cd (hi^3) (6*QS^2):= by exact_mod_cast h
    have hh:=pow_le_pow_left₀ ht hhi 3
    apply (le_div_iff₀ hQ).mpr
    have hp:=mul_le_mul_of_nonneg_right hh (show 0≤(QS:ℝ)/6 by positivity)
    have he:(hi:ℝ)^3/(6*(QS:ℝ)^2)=((hi:ℝ)/QS)^3*((QS:ℝ)/6):= by field_simp <;> ring
    rw [he] at h'
    nlinarith only [hp,h']
  have hsq: t^2/2≤((cd (hi^2) (2*QS):ℕ):ℝ)/QS:= by
    have h:=ceil_ge (hi^2) (2*QS) (by decide)
    have h': (hi:ℝ)^2/(2*(QS:ℝ))≤ cd (hi^2) (2*QS):= by exact_mod_cast h
    have hh:=pow_le_pow_left₀ ht hhi 2
    apply (le_div_iff₀ hQ).mpr
    have hp:=mul_le_mul_of_nonneg_right hh (show 0≤(QS:ℝ)/2 by positivity)
    have he:(hi:ℝ)^2/(2*(QS:ℝ))=((hi:ℝ)/QS)^2*((QS:ℝ)/2):= by field_simp <;> ring
    rw [he] at h'
    nlinarith only [hp,h']
  constructor
  · apply clamp_sub lo _ QS (by decide) _ hsin
    linarith only [hlo,hcub,Real.sin_ge_sub_cube ht]
  · apply clamp_sub QS _ QS (by decide) _ hcos
    rw [div_self hQ.ne']
    linarith only [hsq,Real.one_sub_sq_div_two_le_cos (x:=t)]
set_option maxHeartbeats 500000 in
lemma sine_step_sound (s c:ℕ) (t:ℝ) (ht:0≤ t) (ht':2*t≤ Real.pi/2)
    (hs:(s:ℝ)/QS≤ Real.sin t) (hc:(c:ℝ)/QS≤ Real.cos t):
    ((sinStep s c).1:ℝ)/QS≤ Real.sin (2*t) ∧ ((sinStep s c).2:ℝ)/QS≤ Real.cos (2*t):= by
  have hQ:(0:ℝ)<QS:=by positivity
  have hs0:=Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])
  have hc0:=Real.cos_nonneg_of_mem_Icc (x:=t) ⟨by linarith [Real.pi_pos],by linarith⟩
  constructor
  · unfold sinStep
    have h:=floor_le (2*s*c) QS (by decide)
    have h': ((2*s*c/QS:ℕ):ℝ)≤(2:ℝ)*s*c/QS:= by exact_mod_cast h
    have hh:=mul_le_mul hs hc (by positivity) hs0
    rw [Real.sin_two_mul]
    apply (div_le_iff₀ hQ).mpr
    have hh': (2:ℝ)*s*c/QS≤(2*Real.sin t*Real.cos t)*QS:= by
      have hm:=mul_le_mul_of_nonneg_left hh (show 0≤(2:ℝ)*QS by positivity)
      have heL: 2*(QS:ℝ)*((s:ℝ)/QS*((c:ℝ)/QS))=2*(s:ℝ)*c/QS:= by field_simp <;> ring
      have heR: 2*(QS:ℝ)*(Real.sin t*Real.cos t)=(2*Real.sin t*Real.cos t)*QS:= by ring
      rwa [heL,heR] at hm
    exact h'.trans hh'
  · unfold sinStep
    apply clamp_sub _ QS QS (by decide) _ (Real.cos_nonneg_of_mem_Icc (x:=2*t) ⟨by linarith [Real.pi_pos],ht'⟩)
    have h:=floor_le (2*c*c) QS (by decide)
    have h': ((2*c*c/QS:ℕ):ℝ)≤(2:ℝ)*c*c/QS:= by exact_mod_cast h
    have hh:=pow_le_pow_left₀ (by positivity: 0≤(c:ℝ)/QS) hc 2
    have hd: ((2*c*c/QS:ℕ):ℝ)/QS≤2*Real.cos t^2:= by
      apply (div_le_iff₀ hQ).mpr
      apply h'.trans
      have hm:=mul_le_mul_of_nonneg_left hh (show 0≤(2:ℝ)*QS by positivity)
      convert hm using 1 <;> field_simp <;> ring
    rw [Real.cos_two_mul,div_self hQ.ne']
    linarith
lemma fold_sin_sound (s c n:ℕ) (t:ℝ) (ht:0≤ t) (ht':((2^n:ℕ):ℝ)*t≤ Real.pi/2)
    (hs:(s:ℝ)/QS≤ Real.sin t) (hc:(c:ℝ)/QS≤ Real.cos t):
    let sc:=(List.range n).foldl (fun p _=>sinStep p.1 p.2) (s,c)
    (sc.1:ℝ)/QS≤ Real.sin (((2^n:ℕ):ℝ)*t) ∧ (sc.2:ℝ)/QS≤ Real.cos (((2^n:ℕ):ℝ)*t):= by
  induction n with
  | zero => simpa using And.intro hs hc
  | succ n ih =>
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat] at ht' ⊢
    have hn: ((2^n:ℕ):ℝ)*t≤ Real.pi/2:= by linarith [show 0≤((2^n:ℕ):ℝ)*t by positivity]
    have h:=ih hn
    rw [List.range_succ,List.foldl_append]; simp only [List.foldl_cons,List.foldl_nil]
    have hh:= sine_step_sound _ _ (((2^n:ℕ):ℝ)*t) (by positivity) (by nlinarith only [ht']) h.1 h.2
    convert hh using 1 <;> ring
set_option maxHeartbeats 500000 in
lemma sinCalc_sound (j:ℕ) (hj:j≤256): (sinCalc j:ℝ)/Q≤ Real.sin (Real.pi*(j:ℝ)/512)^2:= by
  let t:=Real.pi*(j:ℝ)/(512*16)
  let lo:=QS*3141592*j/(1000000*512*16)
  let hi:=cd (QS*3141593*j) (1000000*512*16)
  have h:=seed_sound j hj
  have ht':((2^4:ℕ):ℝ)*t≤ Real.pi/2:= by
    dsimp[t]; norm_num
    have hjR: (j:ℝ)≤256:= by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_left hjR Real.pi_pos.le]
  have hh:=fold_sin_sound (lo-cd (hi^3) (6*QS^2)) (QS-cd (hi^2) (2*QS)) 4 t (by dsimp[t]; positivity) ht' h.1 h.2
  let sc:=(List.range 4).foldl (fun p _=>sinStep p.1 p.2) (lo-cd (hi^3) (6*QS^2),QS-cd (hi^2) (2*QS))
  have hs0: (0:ℝ)<QS:=by positivity
  have hsq:=pow_le_pow_left₀ (by positivity: 0≤(sc.1:ℝ)/QS) hh.1 2
  have harg: ((2^4:ℕ):ℝ)*t=Real.pi*(j:ℝ)/512:= by dsimp[t]; norm_num <;> ring
  rw [harg] at hsq
  have hfloor:=floor_le (Q*sc.1^2) (QS^2) (by decide)
  have hf: ((Q*sc.1^2/QS^2:ℕ):ℝ)≤(Q:ℝ)*(sc.1:ℝ)^2/(QS:ℝ)^2:=by exact_mod_cast hfloor
  unfold sinCalc
  change ((Q*sc.1^2/QS^2:ℕ):ℝ)/Q≤_
  apply le_trans _ hsq
  apply (div_le_iff₀ (by positivity:(0:ℝ)<Q)).mpr
  have he: ((sc.1:ℝ)/QS)^2*Q=(Q:ℝ)*(sc.1:ℝ)^2/(QS:ℝ)^2:= by field_simp <;> ring
  rw [he]
  exact hf
end
end Z2n
namespace Z1r
open Real Finset Z2r Z11
noncomputable def H8 (z:ℝ): ℝ:= ∑ i∈range 8,z^(i+1)/((i+1:ℕ):ℝ)
lemma H8_nonneg (z:ℝ) (hz:0≤ z): 0≤ H8 z:= by unfold H8; positivity
lemma H8_mono (z z':ℝ) (hz:0≤ z) (h:z≤ z'): H8 z≤ H8 z':= by
  unfold H8
  apply sum_le_sum; intro i hi
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz h _) (by positivity)
lemma H8_log (z:ℝ) (hz:0≤ z) (hz':z<1): H8 z≤-Real.log (1-z):= by
  unfold H8
  have hs:=Real.hasSum_pow_div_log_of_abs_lt_one (show |z|<1 by rwa [abs_of_nonneg hz])
  rw [←hs.tsum_eq]
  simpa only [Nat.cast_add,Nat.cast_one] using
    hs.summable.sum_le_tsum (range 8) (fun i hi=>by positivity)
def foldH (x n:ℕ): ℕ×ℕ:= (List.range n).foldl (fun p i=>(p.1*x/Q,p.2+p.1/(i+1))) (x,0)
lemma foldH_succ (x n:ℕ): foldH x (n+1)=((foldH x n).1*x/Q,(foldH x n).2+(foldH x n).1/(n+1)):= by
  unfold foldH
  rw [List.range_succ,List.foldl_append]
  rfl
set_option maxHeartbeats 500000 in
lemma foldH_sound (x n:ℕ) (z:ℝ) (hz:0≤ z) (hx:(x:ℝ)/Q≤ z):
    ((foldH x n).1:ℝ)/Q≤ z^(n+1) ∧ ((foldH x n).2:ℝ)/Q≤∑ i∈range n,z^(i+1)/((i+1:ℕ):ℝ):= by
  induction n with
  | zero => simpa [foldH] using hx
  | succ n ih =>
    rw [foldH_succ]
    constructor
    · have hfloor:=floor_le ((foldH x n).1*x) Q (by decide)
      have hf: (((foldH x n).1*x/Q:ℕ):ℝ)≤((foldH x n).1:ℝ)*(x:ℝ)/Q:= by exact_mod_cast hfloor
      have hq:(0:ℝ)<Q:=by positivity
      apply (div_le_iff₀ hq).mpr
      apply hf.trans
      have hm:=mul_le_mul ih.1 hx (by positivity) (by positivity)
      rw [pow_succ]
      have hM:=mul_le_mul_of_nonneg_right hm hq.le
      convert hM using 1 <;> field_simp <;> ring
    · have hq:(0:ℝ)<Q:=by positivity
      have h: (((foldH x n).2+(foldH x n).1/(n+1):ℕ):ℝ)/Q =
          ((foldH x n).2:ℝ)/Q+(((foldH x n).1/(n+1):ℕ):ℝ)/Q:= by rw [Nat.cast_add,add_div]
      rw [h,Finset.sum_range_succ]
      apply add_le_add ih.2
      have hh:=floor_le (foldH x n).1 (n+1) (by omega)
      have hf: (((foldH x n).1/(n+1):ℕ):ℝ)≤((foldH x n).1:ℝ)/((n+1:ℕ):ℝ):= by exact_mod_cast hh
      apply (div_le_iff₀ hq).mpr
      apply hf.trans
      have hi:= div_le_div_of_nonneg_right ih.1 (show 0≤((n+1:ℕ):ℝ) by positivity)
      have hj:=mul_le_mul_of_nonneg_right hi hq.le
      convert hj using 1 <;> field_simp <;> ring
lemma hCalc_sound (j:ℕ): (hCalc j:ℝ)/Q≤ H8 ((j:ℝ)/1024):= by
  have hh:=floor_le (j*Q) 1024 (by decide)
  have hx: (((j*Q/1024:ℕ):ℝ))/Q≤(j:ℝ)/1024:= by
    apply (div_le_iff₀ (by positivity:(0:ℝ)<Q)).mpr
    push_cast at hh
    have h: (j:ℝ)/1024*Q=(j:ℝ)*(Q:ℝ)/1024:= by ring
    rw [h]
    exact hh
  exact (foldH_sound (j*Q/1024) 8 ((j:ℝ)/1024) (by positivity) hx).2
end Z1r
namespace Z25
open Real Z2r
lemma sin_sq_shift (x:ℝ) (n:ℕ): Real.sin (x+n*Real.pi)^2=Real.sin x^2:= by
  rw [Real.sin_sq_eq_half_sub,Real.sin_sq_eq_half_sub,
    show 2*(x+n*Real.pi)=2*x+n*(2*Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]
lemma sin_sq_interval (x δ:ℝ) (hδ:0≤δ) (h1:δ≤ x) (h2:x≤1-δ):
    Real.sin (Real.pi*δ)^2≤ Real.sin (Real.pi*x)^2:= by
  have hp:=Real.pi_pos
  have hδ₂:δ≤1/2:= by linarith
  have hs: 0≤ Real.sin (Real.pi*δ):= Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith only [hp,hδ₂,mul_le_mul_of_nonneg_left hδ₂ hp.le])
  by_cases hx:x≤1/2
  · apply pow_le_pow_left₀ hs _ 2
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [mul_nonneg hp.le hδ]
    · nlinarith only [mul_le_mul_of_nonneg_left hx hp.le]
    · gcongr
  · rw [←Real.sin_pi_sub (Real.pi*x)]
    apply pow_le_pow_left₀ hs _ 2
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [mul_nonneg hp.le hδ]
    · nlinarith only [mul_le_mul_of_nonneg_left (show 1/2≤ x by linarith) hp.le]
    · nlinarith only [mul_le_mul_of_nonneg_left (show δ≤1-x by linarith) hp.le]
set_option maxHeartbeats 500000 in
lemma level_sound (lo hi k J:ℕ) (hJ:0<J) (hlo:lo≤ hi)
    (x:ℝ) (hx1:(lo:ℝ)/D≤ x) (hx2:x≤(hi:ℝ)/D):
    Real.sin (Real.pi*((level lo hi k J:ℕ):ℝ)/(2*J))^2≤ Real.sin (Real.pi*(k:ℝ)^2*x)^2:= by
  let m:ℕ:=k*k*lo%D
  let len:ℕ:=k*k*(hi-lo)
  let q:ℕ:=k*k*lo/D
  have hdiv: (D:ℝ)>0:=by norm_num[D]
  have hm:m<D:= Nat.mod_lt _ (by decide)
  have hq: (m:ℝ)+(D:ℝ)*q=(k:ℝ)^2*lo:= by
    have h:=Nat.mod_add_div (k*k*lo) D
    rw [pow_two]
    exact_mod_cast (show m+D*q=k*k*lo from h)
  have hLen: (len:ℝ)=(k:ℝ)^2*((hi:ℝ)-lo):= by dsimp[len]; rw[Nat.cast_mul,Nat.cast_sub hlo]; push_cast; ring
  have hLow: (m:ℝ)/D≤(k:ℝ)^2*x-q:= by
    apply (div_le_iff₀ hdiv).mpr
    have h:=mul_le_mul_of_nonneg_left ((div_le_iff₀ hdiv).mp hx1) (sq_nonneg (k:ℝ))
    nlinarith only [h,hq]
  have hHigh: (k:ℝ)^2*x-q≤((m:ℝ)+len)/D:= by
    apply (le_div_iff₀ hdiv).mpr
    have h:=mul_le_mul_of_nonneg_left ((le_div_iff₀ hdiv).mp hx2) (sq_nonneg (k:ℝ))
    nlinarith only [h,hq,hLen]
  change Real.sin (Real.pi*((if m+len≥ D then 0 else min m (D-m-len)*(2*J)/D:ℕ):ℝ)/(2*J))^2≤_
  by_cases ht:m+len≥ D
  · simp [ht,sq_nonneg]
  · rw [if_neg ht]
    let w: ℕ:= min m (D-m-len)
    let l:= w*(2*J)/D
    let δ:ℝ:=(l:ℝ)/(2*J)
    have hδ0:0≤δ:=by dsimp[δ]; positivity
    have hδ: (l:ℝ)*D≤(w:ℝ)*(2*J):= by
      have hn: l*D≤ w*(2*J):= Nat.div_mul_le_self _ _
      exact_mod_cast hn
    have hJr:(0:ℝ)<2*J:=by exact_mod_cast (show 0<2*J by omega)
    have hδ1: δ≤(m:ℝ)/D:= by
      dsimp[δ]; apply (div_le_div_iff₀ hJr hdiv).mpr
      have hh: (w:ℝ) ≤ (m:ℝ):= by exact_mod_cast (show w≤ m from min_le_left _ _)
      exact hδ.trans (mul_le_mul_of_nonneg_right hh hJr.le)
    have hδ2: δ≤1-((m:ℝ)+len)/D:= by
      have he: ((D-m-len:ℕ):ℝ)=(D:ℝ)-m-len:= by rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      have hh: (w:ℝ) ≤ ((D-m-len:ℕ):ℝ):= by exact_mod_cast (show w≤ D-m-len from min_le_right _ _)
      rw [he] at hh
      change (l:ℝ)/(2*J)≤1-((m:ℝ)+len)/D
      rw [show 1-((m:ℝ)+len)/D=((D:ℝ)-m-len)/D by field_simp; ring]
      apply (div_le_div_iff₀ hJr hdiv).mpr
      exact hδ.trans (mul_le_mul_of_nonneg_right hh hJr.le)
    have hh:=sin_sq_interval ((k:ℝ)^2*x-q) δ hδ0 (hδ1.trans hLow) (by linarith only [hHigh,hδ2])
    have hs:=sin_sq_shift (Real.pi*((k:ℝ)^2*x-q)) q
    rw [show Real.pi*((k:ℝ)^2*x-q)+(q:ℝ)*Real.pi=Real.pi*(k:ℝ)^2*x by ring] at hs
    rw [hs]
    change Real.sin (Real.pi*(l:ℝ)/(2*J))^2≤_
    simpa [δ,mul_div_assoc] using hh
end Z25
namespace Z2s
open Real Z2r
noncomputable section
set_option maxHeartbeats 500000 in
lemma z74 (b sq norm cut:ℕ) (M:ℝ) (hM0:0<M) (hM:M≤ b)
    (hcheck:b*65536^2≤ sq^2 ∧ 88*b^4*sq≤7*65536*norm ∧ cut*88*b^2*sq≤35*D*65536):
    4*Real.pi*M^4*Real.sqrt M≤ norm ∧ (cut:ℝ)/D≤2.5/(2*Real.pi*M^2*Real.sqrt M):= by
  have hs0: (0:ℝ)≤ sq/65536:= by positivity
  have hs: Real.sqrt (b:ℝ)≤(sq:ℝ)/65536:= by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hs0,?_⟩
    have hh: (b:ℝ)*65536^2≤(sq:ℝ)^2:= by exact_mod_cast hcheck.1
    rw [div_pow]; exact (le_div_iff₀ (by positivity)).mpr hh
  have hSM: Real.sqrt M≤(sq:ℝ)/65536:= (Real.sqrt_le_sqrt hM).trans hs
  have hb: 0≤(b:ℝ):= by positivity
  have hpi: Real.pi≤22/7:= by linarith [Real.pi_lt_d4]
  constructor
  · calc
      _ ≤ 4*(22/7)*(b:ℝ)^4*((sq:ℝ)/65536):= by gcongr
      _ ≤ _:= by
        have hh: (88:ℝ)*(b:ℝ)^4*sq≤7*65536*norm:= by exact_mod_cast hcheck.2.1
        rw [show 4*(22/7)*(b:ℝ)^4*((sq:ℝ)/65536) = (88*(b:ℝ)^4*sq)/(7*65536) by ring]
        apply (div_le_iff₀ (by norm_num)).mpr
        nlinarith only [hh]
  · apply (le_div_iff₀ (by positivity)).mpr
    have hcut: 0≤(cut:ℝ)/D:= by positivity
    calc
      _ ≤ ((cut:ℝ)/D)*(2*(22/7)*((b:ℝ)^2*((sq:ℝ)/65536))):= by
        apply mul_le_mul_of_nonneg_left _ hcut
        have h2: M^2≤(b:ℝ)^2:= pow_le_pow_left₀ hM0.le hM 2
        have hu:= mul_le_mul h2 hSM (Real.sqrt_nonneg _) (sq_nonneg _)
        have hv:= mul_le_mul hpi hu (by positivity) (by norm_num: (0:ℝ)≤22/7)
        nlinarith only [hv]
      _ ≤ 2.5:= by
        have hh: (cut:ℝ)*88*(b:ℝ)^2*sq≤35*(D:ℝ)*65536:= by exact_mod_cast hcheck.2.2
        have hd: (D:ℝ)>0:= by norm_num [D]
        rw [show ((cut:ℝ)/D)*(2*(22/7)*((b:ℝ)^2*((sq:ℝ)/65536)))=(cut*88*(b:ℝ)^2*sq)/(14*65536*(D:ℝ)) by ring]
        apply (div_le_iff₀ (by positivity)).mpr
        have he: (2.5:ℝ)*(14*65536*(D:ℝ))=35*(D:ℝ)*65536:= by ring
        rw [he]
        exact hh
end
end Z2s
namespace Z2v
open Z2r Z2u Z2w
lemma mono_bounded (f:ℕ→ℕ) (N:ℕ) (h:∀ j<N,f j≤ f (j+1)) (x y:ℕ) (hxy:x≤ y) (hy:y≤ N): f x≤ f y:= by
  have hf:Monotone (fun j=>f (min j N)):= by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hj:j<N
    · rw [min_eq_left (by omega: j≤ N),min_eq_left (by omega: j+1≤ N)]
      exact h j hj
    · rw [min_eq_right (by omega: N≤ j),min_eq_right (by omega: N≤ j+1)]
  simpa only [min_eq_left (hxy.trans hy),min_eq_left hy] using hf hxy
lemma sine_mono (x y:ℕ) (hxy:x≤ y) (hy:y≤256): get 32 z76 x≤ get 32 z76 y:= by
  apply mono_bounded _ 256 _ _ _ hxy hy
  intro j hj
  exact of_decide_eq_true (List.all_eq_true.mp sineMono j (List.mem_range.mpr hj))
lemma log_mono (x y:ℕ) (hxy:x≤ y) (hy:y≤1024): get 32 z8a x≤ get 32 z8a y:= by
  apply mono_bounded _ 1024 _ _ _ hxy hy
  intro j hj
  exact of_decide_eq_true (List.all_eq_true.mp hMono j (List.mem_range.mpr hj))
lemma sine_bound (y:ℕ) (hy:y≤256): get 32 z76 y≤ Q:=
  of_decide_eq_true (List.all_eq_true.mp sineBound y (List.mem_range.mpr (by omega)))
lemma log_bound (y:ℕ) (hy:y≤1024): get 32 z8a y≤8*Q:=
  of_decide_eq_true (List.all_eq_true.mp hBound y (List.mem_range.mpr (by omega)))
lemma log_index_le (w j:ℕ) (hw:w≤ Q) (hj:j≤256):
    (w*get 32 z76 j/Q)*1024/Q≤1024:= by
  have hs:=sine_bound j hj
  have hprod: w*get 32 z76 j≤ Q*Q:=Nat.mul_le_mul hw hs
  have hdiv:w*get 32 z76 j/Q≤ Q:= Nat.div_le_of_le_mul hprod
  apply Nat.div_le_of_le_mul
  simpa [Nat.mul_comm] using Nat.mul_le_mul_right 1024 hdiv
lemma term_mono (W k x y:ℕ) (hW:get 32 W (k-1)≤ Q) (hxy:x≤ y) (hy:y≤256):
    term z76 z8a W k x≤ term z76 z8a W k y:= by
  unfold term
  apply log_mono
  · apply Nat.div_le_div_right
    apply Nat.mul_le_mul_right
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_left _ (sine_mono x y hxy hy)
  · exact log_index_le _ _ hW hy
lemma term_zero (W k:ℕ): term z76 z8a W k 0=0:= by simp [term,sineZero,hZero]
lemma term_bound (W k j:ℕ) (hW:get 32 W (k-1)≤ Q) (hj:j≤256):
    term z76 z8a W k j≤8*Q:= by exact log_bound _ (log_index_le _ _ hW hj)
end Z2v
namespace Z36
open Real Z2r Z11 Z2a Z2j
set_option maxHeartbeats 250000 in
lemma lower_exp_weight (a k:ℕ) (ha:0<a) (hk:k≤4*a):
    (((List.range 16).foldl (fun x _=>weightStep x) (QW-cd (QW*k*k) (a*a*65536)):ℕ):ℝ)/QW ≤ Real.exp (-(k:ℝ)^2/(a:ℝ)^2):= by
  let n:=QW*k*k
  let d:=a*a*65536
  have hd:0<d:= by dsimp[d]; positivity
  have hqa:0<(a:ℝ):=by exact_mod_cast ha
  have hnat: n≤ QW*d:= by
    have hh:=Nat.pow_le_pow_left hk 2
    dsimp[n,d]; norm_num[QW] at *; nlinarith only [hh,sq_nonneg a]
  have hc:=ceil_le_nat n d QW hd hnat
  let t:ℝ:= (k:ℝ)^2/(a:ℝ)^2/65536
  have hbase: ((QW-cd n d:ℕ):ℝ)/QW≤ Real.exp (-t):= by
    rw [Nat.cast_sub hc]
    have hh:=ceil_ge n d hd
    have he: (n:ℝ)/(d:ℝ)=(QW:ℝ)*t:= by dsimp[n,d,t]; push_cast; field_simp <;> ring
    rw [he] at hh
    have hmul:=div_le_div_of_nonneg_right hh (show (0:ℝ)≤ QW by positivity)
    have hq:(0:ℝ)<QW:=by positivity
    have hle: ((QW:ℝ)-(cd n d:ℝ))/QW≤1-t:= by
      apply (div_le_iff₀ hq).mpr
      nlinarith only [hh]
    exact hle.trans (by linarith [Real.add_one_le_exp (-t)])
  have hfold:=fold_square_lower QW (QW-cd n d) 16 (Real.exp (-t)) QWpos (Real.exp_nonneg _) hbase
  rw [←Real.exp_nat_mul] at hfold
  have harg: ((2^16:ℕ):ℝ)*(-t)=-(k:ℝ)^2/(a:ℝ)^2:= by dsimp[t]; norm_num; ring
  rw [harg] at hfold
  exact hfold
lemma frac_mono (x e:ℝ) (hx:0≤ x) (hxe:x≤ e) (he:e≤1): 4*x/(1+x)^2≤4*e/(1+e)^2:= by
  have he0:=hx.trans hxe
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hm: 0≤(e-x)*(1-e*x):= mul_nonneg (sub_nonneg.mpr hxe) (by nlinarith [mul_le_mul_of_nonneg_right he hx,hxe,he])
  nlinarith only [hm]
set_option maxHeartbeats 250000 in
lemma weight_lower (a k:ℕ) (M:ℝ) (ha:0<a) (hk:k≤4*a) (hM:(a:ℝ)≤ M):
    (z7r a k:ℝ)/Q≤4*p M k*(1-p M k):= by
  let x:ℕ:= (List.range 16).foldl (fun x _=>weightStep x) (QW-cd (QW*k*k) (a*a*65536))
  let l:ℝ:= (x:ℝ)/QW
  let e:ℝ:= Real.exp (-(k:ℝ)^2/(a:ℝ)^2)
  have hle: l≤ e:= lower_exp_weight a k ha hk
  have hl:0≤ l:=by dsimp[l]; positivity
  have he:e≤1:=by dsimp[e]; apply Real.exp_le_one_iff.mpr; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have h0: (z7r a k:ℝ)/Q≤4*l/(1+l)^2:= by
    unfold z7r
    change ((Q*4*x*QW/((QW+x)^2):ℕ):ℝ)/Q≤_
    have hf:=floor_le (Q*4*x*QW) ((QW+x)^2) (by positivity)
    apply (div_le_iff₀ (by positivity:(0:ℝ)<Q)).mpr
    have heq: 4*l/(1+l)^2*(Q:ℝ)=(Q:ℝ)*4*x*QW/((QW:ℝ)+x)^2:= by
      dsimp[l]
      field_simp <;> ring
    rw [heq]
    push_cast at hf
    exact hf
  apply h0.trans
  apply (frac_mono l e hl hle he).trans
  have heq: 4*e/(1+e)^2 = 4*p (a:ℝ) k*(1-p (a:ℝ) k):= by
    rw [p_ratio,r_pow]
    change 4*e/(1+e)^2=4*(e/(1+e))*(1-e/(1+e))
    have he0: 0<e:= Real.exp_pos _
    field_simp [show 1+e≠0 by linarith] <;> ring
  rw [heq]
  have hm:= pvar_mono (a:ℝ) M k (by exact_mod_cast ha) hM
  nlinarith only [hm]
end Z36
namespace Z2z
open Real Finset Z2r Z2u Z2w
open Z11 Z2n Z36 Z1r Z25
open Z2a Z2j Z1s Z2x
noncomputable section
lemma sine_lookup (j:ℕ) (hj:j≤256): (get 32 z76 j:ℝ)/Q≤ Real.sin (Real.pi*(j:ℝ)/512)^2:= by
  have h:=List.all_eq_true.mp sines_check j (List.mem_range.mpr (by omega))
  rw [beq_iff_eq] at h
  rw [h]
  exact sinCalc_sound j hj
lemma log_lookup (j:ℕ) (hj:j≤1024): (get 32 z8a j:ℝ)/Q≤ H8 ((j:ℝ)/1024):= by
  have h:=List.all_eq_true.mp hlog_check j (List.mem_range.mpr (by omega))
  rw [beq_iff_eq] at h
  rw [h]
  exact hCalc_sound j
lemma weight_lookup (a W k:ℕ) (ha:0<a) (hk:1≤ k) (hk':k≤4*a) (M:ℝ) (hM:(a:ℝ)≤ M)
    (hW:(List.range (4*a)).all (fun i=>get 32 W i==z7r a (i+1))=true):
    (get 32 W (k-1):ℝ)/Q≤4*p M k*(1-p M k):= by
  have h:=List.all_eq_true.mp hW (k-1) (List.mem_range.mpr (by omega))
  rw [beq_iff_eq,show k-1+1=k by omega] at h
  rw [h]
  exact weight_lower a k M ha hk' hM
lemma norm_h8 (p x z:ℝ) (hp:0≤ p) (hP:p≤1) (hz:0≤ z) (hzy:z≤ y p x):
    ‖centered p x‖≤ Real.exp (-H8 z/2):= by
  have hY:y p x≤1:= by
    have he: ‖centered p x‖^2=1-y p x:= centered_sq p x
    linarith only [he,sq_nonneg ‖centered p x‖]
  by_cases h1:y p x=1
  · have hn:‖centered p x‖^2=0:= by rw [show ‖centered p x‖^2=1-y p x from centered_sq p x,h1]; norm_num
    have hz0:‖centered p x‖=0:= by nlinarith [norm_nonneg (centered p x)]
    rw [hz0]; positivity
  · have hlt:y p x<1:= lt_of_le_of_ne hY h1
    have z8a:= (H8_mono z (y p x) hz hzy).trans (H8_log _ (hz.trans hzy) hlt)
    have he:Real.exp (-H8 z)≥1-y p x:= by
      have hh:=Real.exp_le_exp.mpr (show Real.log (1-y p x)≤-H8 z by linarith)
      rwa [Real.exp_log (by linarith)] at hh
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
    rw [show ‖centered p x‖^2=1-y p x from centered_sq p x,←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-H8 z/2)=-H8 z by ring]
    exact he
set_option maxHeartbeats 500000 in
lemma term_bound (W k j:ℕ) (hj:j≤256) (hW:(get 32 W (k-1):ℝ)/Q≤1)
    (p θ:ℝ) (hp:0≤ p) (hp':p≤1)
    (hw:(get 32 W (k-1):ℝ)/Q≤4*p*(1-p))
    (hs:Real.sin (Real.pi*(j:ℝ)/512)^2≤ Real.sin (θ/2)^2):
    ‖centered p θ‖≤ Real.exp (-(term z76 z8a W k j:ℝ)/(2*Q)):= by
  let w:=get 32 W (k-1)
  let s:=get 32 z76 j
  let c:=w*s/Q
  let i:=c*1024/Q
  have hq:(0:ℝ)<Q:=by positivity
  have hS:(s:ℝ)/Q≤ Real.sin (θ/2)^2:= (sine_lookup j hj).trans hs
  have hC:(c:ℝ)/Q≤(w:ℝ)/Q*((s:ℝ)/Q):= by
    have h: (c:ℝ)≤(w:ℝ)*(s:ℝ)/Q:= by simpa only [Nat.cast_mul] using floor_le (w*s) Q (by decide)
    calc
      _ ≤ ((w:ℝ)*(s:ℝ)/Q)/Q:= div_le_div_of_nonneg_right h hq.le
      _ = _:= by ring
  have hI:(i:ℝ)/1024≤(c:ℝ)/Q:= by
    have h: (i:ℝ)≤(c:ℝ)*1024/Q:= by simpa only [Nat.cast_mul,Nat.cast_ofNat] using floor_le (c*1024) Q (by decide)
    apply (div_le_iff₀ (by norm_num:(0:ℝ)<1024)).mpr
    calc
      _ ≤ (c:ℝ)*1024/Q:= h
      _ = _:= by ring
  have hz:(i:ℝ)/1024≤ y p θ:= by
    unfold y
    exact hI.trans (hC.trans (mul_le_mul hw hS (by positivity) (by positivity)))
  have hy:y p θ≤1:=by
    have he: ‖centered p θ‖^2=1-y p θ:= centered_sq p θ
    linarith only [he,sq_nonneg ‖centered p θ‖]
  have hiR: (i:ℝ)≤1024:= by
    have h:= (div_le_iff₀ (by norm_num:(0:ℝ)<1024)).mp (hz.trans hy)
    linarith only [h]
  have hi:i≤1024:=by exact_mod_cast hiR
  have hterm: (term z76 z8a W k j:ℝ)/Q≤ H8 ((i:ℝ)/1024):= log_lookup i hi
  apply (norm_h8 p θ ((i:ℝ)/1024) hp hp' (by positivity) hz).trans
  apply Real.exp_le_exp.mpr
  rw [show -(term z76 z8a W k j:ℝ)/(2*Q)=-((term z76 z8a W k j:ℝ)/Q)/2 by field_simp <;> ring]
  linarith only [hterm]
end
end Z2z
namespace Z2f
open Real Finset Complex Z2r Z11 Z2a Z2j Z1t
noncomputable section
lemma normRate_sound (N fac S:ℕ):
    (N:ℝ)*((fac:ℝ)/Q)*Real.exp (-(S:ℝ)/(2*Q))≤(normRate N fac S:ℝ)/R:= by
  let A:=expUpper S
  let b:=cd (fac*A) Q
  have e1: (fac:ℝ)*(A:ℝ)/Q≤(b:ℝ):= by
    have h:=ceil_ge (fac*A) Q (by decide)
    push_cast at h
    exact h
  have e2: (N:ℝ)*(b:ℝ)*(R:ℝ)/E≤(normRate N fac S:ℝ):= by
    have h:=ceil_ge (N*b*R) E (by decide)
    push_cast at h
    exact h
  have he0:= expUpper_sound S
  calc
    _ ≤ (N:ℝ)*((fac:ℝ)/Q)*((A:ℝ)/E):= by
      exact mul_le_mul_of_nonneg_left he0 (by positivity)
    _ = (N:ℝ)/E*((fac:ℝ)*(A:ℝ)/Q):= by ring
    _ ≤ (N:ℝ)/E*(b:ℝ):= mul_le_mul_of_nonneg_left e1 (by positivity)
    _ ≤ _:= by
      apply (le_div_iff₀ (by positivity:(0:ℝ)<R)).mpr
      rw [show (N:ℝ)/E*(b:ℝ)*R=(N:ℝ)*(b:ℝ)*R/E by ring]
      exact e2
def factorInt (a hi:ℕ):= min (2*Q) (cd Q (a*a)+cd (44*hi) 7)
set_option maxHeartbeats 500000 in
lemma factor_sound (a hi:ℕ) (ha:0<a) (M x:ℝ) (hM:(a:ℝ)≤ M) (hx0:0≤ x) (hx:x≤(hi:ℝ)/D):
    ‖factor M (2*Real.pi*x)‖≤(factorInt a hi:ℝ)/Q:= by
  have haR:0<(a:ℝ):=by exact_mod_cast ha
  have hM0:0<M:=haR.trans_le hM
  have h1:‖factor M (2*Real.pi*x)‖≤ 2:= by
    unfold factor
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r_pos M).le,Z1s.E_norm,mul_one]
    linarith [r_le_one M]
  have hfar:=factor_norm M (2*Real.pi*x) hM0
  rw [abs_of_nonneg (by positivity)] at hfar
  have h2:(1:ℝ)/M^2≤ 1/(a:ℝ)^2:= one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ haR.le hM 2)
  have hb: (1:ℝ)/(a:ℝ)^2≤(cd Q (a*a):ℝ)/Q:= by
    have h:=ceil_ge Q (a*a) (by positivity)
    push_cast at h
    apply (le_div_iff₀ (by positivity:(0:ℝ)<Q)).mpr
    rw [show (1:ℝ)/(a:ℝ)^2*Q=(Q:ℝ)/((a:ℝ)*(a:ℝ)) by ring]
    exact h
  have hπ:Real.pi≤ 22/7:=by linarith [Real.pi_lt_d4]
  have h3:2*Real.pi*x≤(cd (44*hi) 7:ℝ)/Q:= by
    have hh:=ceil_ge (44*hi) 7 (by decide)
    push_cast at hh
    have he:(2*Real.pi*x)≤(44/7:ℝ)*((hi:ℝ)/D):= by gcongr; linarith
    apply he.trans
    apply (le_div_iff₀ (by positivity:(0:ℝ)<Q)).mpr
    change (44/7:ℝ)*((hi:ℝ)/D)*D≤ _
    convert hh using 1 <;> field_simp <;> ring
  unfold factorInt
  rw [Nat.cast_min,←min_div_div_right (by positivity: 0≤(Q:ℝ)),Nat.cast_add,add_div]
  apply le_min
  · simpa using h1
  · linarith only [hfar,h2,hb,h3]
end
end Z2f
namespace Z1h
open Finset Zo Z2r Z18
lemma ge_enc (e t:ℕ) (f:ℕ→ℕ) (ht:t<G) (hf:∀ i<2^e,f i<G):
    geMask e (enc B f (2^e)) t = enc B (fun i=>if t≤ f i then 1 else 0) (2^e):= by
  let N:=2^e
  have hge: G*rep e=enc B (fun _=>G) N:= by rw [rep_eq,←enc_mul]; simp[N]
  have hte: t*rep e=enc B (fun _=>t) N:= by rw [rep_eq,←enc_mul]; simp[N]
  have hsub: ∀ i<N,t≤ f i+G:= by intro i hi; omega
  have hfit: ∀ i<N,f i+G-t<B:= by intro i hi; have h:=hf i hi; rw [B_eq]; omega
  unfold geMask
  rw [hge,hte,←enc_add,enc_sub _ _ _ _ hsub]
  rw [enc_and L N (by decide) _ _ hfit (fun i hi=>by decide)]
  have he: enc B (fun i=>(f i+G-t)&&&G) N = enc B (fun i=>G*(if t≤ f i then 1 else 0)) N:= by
    unfold enc; apply sum_congr rfl; intro i hi
    have hh:=hfit i (mem_range.mp hi)
    change ((f i+G-t)&&&G)*B^i=G*(if t≤ f i then 1 else 0)*B^i
    rw [and_high _ hh]
    by_cases h:t≤ f i
    · simp [h,show G≤ f i+G-t by omega]
    · simp [h,show ¬G≤ f i+G-t by omega]
  rw [he,enc_shift_guard]
lemma le_enc (e t:ℕ) (f:ℕ→ℕ) (ht:t<G) (hf:∀ i<2^e,f i<G):
    leMask e (enc B f (2^e)) t = enc B (fun i=>if f i≤ t then 1 else 0) (2^e):= by
  let N:=2^e
  have hge: G*rep e=enc B (fun _=>G) N:= by rw [rep_eq,←enc_mul]; simp[N]
  have hte: t*rep e=enc B (fun _=>t) N:= by rw [rep_eq,←enc_mul]; simp[N]
  have hsub: ∀ i<N,f i≤ t+G:= by intro i hi; have h:=hf i hi; omega
  have hfit: ∀ i<N,t+G-f i<B:= by intro i hi; rw [B_eq]; omega
  unfold leMask
  rw [hge,hte,←enc_add,enc_sub _ _ _ _ hsub]
  rw [enc_and L N (by decide) _ _ hfit (fun i hi=>by decide)]
  have he: enc B (fun i=>(t+G-f i)&&&G) N = enc B (fun i=>G*(if f i≤ t then 1 else 0)) N:= by
    unfold enc; apply sum_congr rfl; intro i hi
    have hh:=hfit i (mem_range.mp hi)
    change ((t+G-f i)&&&G)*B^i=G*(if f i≤ t then 1 else 0)*B^i
    rw [and_high _ hh]
    by_cases h:f i≤ t
    · simp [h,show G≤ t+G-f i by omega]
    · simp [h,show ¬G≤ t+G-f i by have h':=hf i (mem_range.mp hi); omega]
  rw [he,enc_shift_guard]
lemma phase_enc (e start width k:ℕ) (hfit:∀ i<2^e,(i+start)*width*k*k<B):
    phase e start width k=enc B (fun i=>((i+start)*width*k*k)%D) (2^e):= by
  let N:=2^e
  have hs: idx e+start*rep e=enc B (fun i=>i+start) N:= by
    rw [idx_eq,rep_eq,←enc_mul,←enc_add]; simp[N]
  have hraw: (idx e+start*rep e)*width*k*k=enc B (fun i=>(i+start)*width*k*k) N:= by
    rw [hs]; unfold enc; simp_rw [Finset.sum_mul]; apply sum_congr rfl; intro i hi; ring
  have hm: (D-1)*rep e=enc B (fun _=>D-1) N:= by rw [rep_eq,←enc_mul]; simp[N]
  unfold phase
  rw [hraw,hm,enc_and L N (by decide) _ _ hfit (fun i hi=>by decide)]
  unfold enc
  apply sum_congr rfl; intro i hi
  change (((i+start)*width*k*k)&&&(D-1))*B^i=((i+start)*width*k*k%D)*B^i
  rw [show D-1=2^24-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
end Z1h
namespace Z1g
open Finset Zo Z2r Z18 Z1h
lemma active_iff (m len j:ℕ) (hm:m<D) (hj:0<j) (hj32:j≤32):
    j≤(if m+len≥ D then 0 else min m (D-m-len)*64/D) ↔
      len+2*(D*j/64)≤ D ∧ D*j/64≤ m ∧ m≤ D-len-D*j/64:= by
  have ht: D*j/64=262144*j:= by
    norm_num[D]; omega
  rw [ht]
  by_cases h:m+len≥ D
  · rw [if_pos h]; norm_num [D] at *; omega
  · rw [if_neg h,Nat.le_div_iff_mul_le (by decide: 0<D)]
    norm_num [D] at *
    by_cases hm': m≤16777216-m-len
    · rw [min_eq_left hm']; omega
    · rw [min_eq_right (by omega: 16777216-m-len≤ m)]; omega
lemma levelMask_enc (e start k j:ℕ) (hk:1≤ k) (hk160:k≤160) (hj:0<j) (hj32:j≤32)
    (hstart:start+2^e≤32768):
    levelMask e 256 k 32 j (phase e start 256 k)=enc B (fun i=>if j≤ level ((start+i)*256) ((start+i+1)*256) k 32 then 1 else 0) (2^e):= by
  let f:=fun i:ℕ=>((i+start)*256*k*k)%D
  have hfit: ∀ i<2^e,(i+start)*256*k*k<B:= by
    intro i hi
    have hidx: i+start≤32768:= by omega
    have hmul:= Nat.mul_le_mul (Nat.mul_le_mul_right 256 hidx) hk160
    have hmul2:=Nat.mul_le_mul hmul hk160
    exact hmul2.trans_lt (by decide)
  have hf: ∀ i<2^e,f i<G:= by intro i hi; exact (Nat.mod_lt _ (by decide: 0<D)).trans (by decide)
  have ht: D*j/(2*32)<G:= by
    have he: D*j/(2*32)≤ D*32/(2*32):=Nat.div_le_div_right (Nat.mul_le_mul_left D hj32)
    exact he.trans_lt (by decide)
  have hlev (i:ℕ): j≤ level ((start+i)*256) ((start+i+1)*256) k 32 ↔
    k*k*256+2*(D*j/64)≤ D ∧ D*j/64≤ f i ∧ f i≤ D-k*k*256-D*j/64:= by
    unfold level f
    have hdiff: (start+i+1)*256-(start+i)*256=256:= by omega
    rw [hdiff]
    have hp: k*k*((start+i)*256)=(i+start)*256*k*k:= by ring
    rw [hp]
    exact active_iff _ _ j (Nat.mod_lt _ (by decide)) hj hj32
  rw [phase_enc e start 256 k hfit]
  change levelMask e 256 k 32 j (enc B f (2^e))=_
  unfold levelMask
  by_cases h:k*k*256+2*(D*j/(2*32))>D
  · rw [if_pos h]
    unfold enc; apply Eq.symm; apply sum_eq_zero
    intro i hi
    have hnot: ¬j≤ level ((start+i)*256) ((start+i+1)*256) k 32:= by
      intro h'; have hh:=(hlev i).mp h'; exact (not_le_of_gt h) hh.1
    simp [hnot]
  · rw [if_neg h]
    have hh: k*k*256+2*(D*j/(2*32))≤ D:= le_of_not_gt h
    rw [ge_enc e _ f ht hf,le_enc e _ f (by
      have h1: D-k*k*256-D*j/(2*32)≤ D:= by omega
      exact h1.trans_lt (by decide)) hf]
    rw [enc_and L (2^e) (by decide) _ _ (fun i hi=>by split <;> decide) (fun i hi=>by split <;> decide)]
    unfold enc; apply sum_congr rfl; intro i hi
    by_cases h1:D*j/64≤ f i <;> by_cases h2:f i≤ D-k*k*256-D*j/64 <;>
    simp [h1,h2,hlev i,hh]
end Z1g
namespace Z1j
open Z2r Zo Z18 Z1g Finset
lemma telescoping_bounded (f: ℕ → ℕ) (n l: ℕ) (hmono: ∀ i<n,f i≤ f (i+1)):
    (List.range n).foldl
      (fun s i => s+(f (i+1)-f i)*(if i+1≤ l then 1 else 0)) 0
      = f (min n l)-f 0:= by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    rw [ih (fun i hi=>hmono i (by omega))]
    by_cases h:n+1≤ l
    · rw [if_pos h,mul_one,min_eq_left (by omega: n≤ l),min_eq_left h]
      have h0: f 0≤ f n:= by
        have hg: Monotone (fun j=>f (min j (n+1))):= by
          apply monotone_nat_of_le_succ
          intro j
          by_cases hj:j<n+1
          · rw [min_eq_left (by omega: j≤ n+1),min_eq_left (by omega: j+1≤ n+1)]
            exact hmono j hj
          · rw [min_eq_right (by omega: n+1≤ j),min_eq_right (by omega: n+1≤ j+1)]
        have h:=hg (Nat.zero_le n)
        simpa using h
      have h1:= hmono n (by omega)
      omega
    · rw [if_neg h,mul_zero,add_zero,min_eq_right (by omega: l≤ n),min_eq_right (by omega: l≤ n+1)]
lemma level_le (lo hi k J:ℕ): level lo hi k J≤ J:= by
  dsimp only [level]
  split
  · omega
  · rename_i h
    apply Nat.div_le_of_le_mul
    have hmin: 2*min (k*k*lo%D) (D-k*k*lo%D-k*k*(hi-lo))≤ D:= by
      have h1:=min_le_left (k*k*lo%D) (D-k*k*lo%D-k*k*(hi-lo))
      have h2:=min_le_right (k*k*lo%D) (D-k*k*lo%D-k*k*(hi-lo))
      omega
    have hh:=Nat.mul_le_mul_right J hmin
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
end Z1j
namespace Z1j
open Z2r Zo Z18 Z1g Finset
lemma foldl_enc {α: Type} (xs: List α) (f: α→ℕ) (g: α→ℕ→ℕ) (N a:ℕ) (b:ℕ→ℕ)
    (ha:a=enc B b N) (h:∀ i∈xs,f i=enc B (g i) N):
    xs.foldl (fun s i=>s+f i) a=enc B (fun j=>xs.foldl (fun s i=>s+g i j) (b j)) N:= by
  induction xs generalizing a b with
  | nil => exact ha
  | cons i xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [ha,h i (by simp),←enc_add]
    · exact fun j hj=>h j (List.mem_cons_of_mem i hj)
lemma term_packed_prefix (z76 z8a weights e start k n:ℕ) (hk:1≤ k) (hk160:k≤160)
    (hn:n≤32) (hstart:start+2^e≤32768):
    (List.range n).foldl
      (fun s i=>s+(term z76 z8a weights k ((i+1)*256/32)-
        term z76 z8a weights k (i*256/32))*
        levelMask e 256 k 32 (i+1) (phase e start 256 k)) 0
    = enc B (fun j=>(List.range n).foldl
      (fun s i=>s+(term z76 z8a weights k ((i+1)*256/32)-
        term z76 z8a weights k (i*256/32))*
         (if i+1≤ level ((start+j)*256) ((start+j+1)*256) k 32 then 1 else 0)) 0) (2^e):= by
  apply foldl_enc (List.range n) _ _ (2^e) 0 (fun _=>0)
  · simp [enc]
  · intro i hi
    have hi':= List.mem_range.mp hi
    rw [levelMask_enc e start k (i+1) hk hk160 (by omega) (by omega) hstart,←enc_mul]
end Z1j
namespace Z1j
open Z2r Zo Z18 Z1g Finset
lemma term_packed_eq (z76 z8a weights e start k:ℕ) (hk:1≤ k) (hk160:k≤ 160)
    (hstart:start+2^e≤ 32768)
    (hmono:∀ i<32,term z76 z8a weights k (i*256/32)≤ term z76 z8a weights k ((i+1)*256/32))
    (hzero:term z76 z8a weights k 0=0):
    termPacked z76 z8a weights e start 256 k 32=
      enc B (fun j=>term z76 z8a weights k
        (level ((start+j)*256) ((start+j+1)*256) k 32*256/32)) (2^e):= by
  dsimp only [termPacked]
  rw [term_packed_prefix z76 z8a weights e start k 32 hk hk160 (by decide) hstart]
  unfold enc
  apply sum_congr rfl
  intro j hj
  dsimp only
  rw [telescoping_bounded (fun i=>term z76 z8a weights k (i*256/32)) _ _ hmono,
    min_eq_right (level_le _ _ _ _)]
  rw [show term z76 z8a weights k (0*256/32)=0 by simpa using hzero,Nat.sub_zero]
end Z1j
namespace Z1f
open Finset Z2r Zo Z18 Z1h Z1j
def localTerm (z76 z8a weights start k j:ℕ):ℕ:=
  term z76 z8a weights k (level ((start+j)*256) ((start+j+1)*256) k 32*256/32)
def localSum (z76 z8a weights start K j:ℕ):ℕ:=
  ∑ k∈range K,localTerm z76 z8a weights start (k+1) j
lemma foldl_range_eq_sum (f:ℕ→ℕ) (n:ℕ):
    (List.range n).foldl (fun s i=>s+f i) 0=∑ i∈range n,f i:= by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append,Finset.sum_range_succ]; simp only [List.foldl_cons,List.foldl_nil]; rw [ih]
lemma packed_eq (z76 z8a weights e start K:ℕ) (hK:K≤ 160)
    (hstart:start+2^e≤ 32768)
    (hm:∀ k,1≤ k→k≤ K→∀ i<32,term z76 z8a weights k (i*256/32)≤ term z76 z8a weights k ((i+1)*256/32))
    (h0:∀ k,1≤ k→k≤ K→term z76 z8a weights k 0=0):
    packedSum z76 z8a weights e start 256 K 32 =
      enc B (localSum z76 z8a weights start K) (2^e):= by
  unfold packedSum
  have he:=foldl_enc (List.range K) (fun i=>termPacked z76 z8a weights e start 256 (i+1) 32)
    (fun i j=>localTerm z76 z8a weights start (i+1) j) (2^e) 0 (fun _=>0)
    (by simp [enc]) (by
      intro i hi
      have hi':=List.mem_range.mp hi
      exact term_packed_eq z76 z8a weights e start (i+1) (by omega) (by omega) hstart (hm _ (by omega) (by omega)) (h0 _ (by omega) (by omega)))
  rw [he]
  congr 1
  funext j
  unfold localSum
  exact foldl_range_eq_sum (fun i=>localTerm z76 z8a weights start (i+1) j) K
lemma foldl_shift (f:ℕ→ℕ) (xs:List ℕ) (a:ℕ):
    xs.foldl (fun s i=>s+f i) a=a+xs.foldl (fun s i=>s+f i) 0:= by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,zero_add]
    rw [ih (a+f x),ih (f x)]
    omega
lemma packBad_eq (bad:List ℕ) (N:ℕ) (hbound:∀ j∈bad,j<N) (hn:bad.Nodup):
    z73 bad = enc B (fun j=>if j∈bad then 1 else 0) N:= by
  induction bad with
  | nil => simp [z73,enc]
  | cons a bad ih =>
    have ha:=hbound a (by simp)
    have hnot:= (List.nodup_cons.mp hn).1
    have hnd:= (List.nodup_cons.mp hn).2
    have he: z73 (a::bad)=(1 <<< (L*a))+z73 bad:= by
      unfold z73
      simp only [List.foldl_cons,zero_add]
      exact foldl_shift _ _ _
    rw [he,ih (fun j hj=>hbound j (by simp [hj])) hnd]
    have hs: 1 <<< (L*a)=B^a:= by rw [Nat.shiftLeft_eq,one_mul,pow_mul]
    rw [hs]
    have hsingle: (∑ j∈range N,(if j=a then 1 else 0)*B^j) = B^a:= by
      simp [ite_mul,ha]
    unfold enc
    rw [←hsingle,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    by_cases h:j=a
    · subst j; simp[hnot]
    · simp[h,add_comm]
lemma certified_good (z76 z8a weights e start K T:ℕ) (bad:List ℕ)
    (hT:0<T) (hTG:T≤ G) (hK:K≤ 160)
    (hstart:start+2^e≤ 32768)
    (hm:∀ k,1≤ k→k≤ K→∀ i<32,term z76 z8a weights k (i*256/32)≤ term z76 z8a weights k ((i+1)*256/32))
    (h0:∀ k,1≤ k→k≤ K→term z76 z8a weights k 0=0)
    (hfit:∀ j<2^e,localSum z76 z8a weights start K j<G)
    (hbound:∀ j∈bad,j<2^e) (hn:bad.Nodup)
    (hmask:z2 z76 z8a weights e start 256 K 32 T=z73 bad)
    (j:ℕ) (hj:j<2^e) (hgood:j∉bad):
    T≤ localSum z76 z8a weights start K j:= by
  unfold z2 at hmask
  rw [packed_eq z76 z8a weights e start K hK hstart hm h0,le_enc e (T-1) _ (by omega) hfit,packBad_eq bad (2^e) hbound hn] at hmask
  have he:=congrArg (fun x=>x/B^j%B) hmask
  rw [digit B Bpos _ _ _ (fun i hi=>by split <;> decide) hj,
    digit B Bpos _ _ _ (fun i hi=>by split <;> decide) hj] at he
  by_contra h
  have hh:localSum z76 z8a weights start K j≤ T-1:=by omega
  simp [hh,hgood] at he
end Z1f
namespace Z2m
open Real Finset Complex Z2r Z2u
open Z11 Z2z Z2a Z2j Z1s Z1t Z2f
noncomputable section
def valTerm (W lo hi J k:ℕ):= term z76 z8a W k (level lo hi k J*256/J)
lemma scalar_le_sum (W lo hi J n:ℕ):
    scalar z76 z8a W n J lo hi≤∑ k∈range n,valTerm W lo hi J (k+1):= by
  induction n with
  | zero => simp [scalar]
  | succ n ih =>
    unfold scalar
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    change (if scalar z76 z8a W n J lo hi≥ 160*Q then scalar z76 z8a W n J lo hi else scalar z76 z8a W n J lo hi+valTerm W lo hi J (n+1))≤ _
    rw [Finset.sum_range_succ]
    split <;> omega
set_option maxRecDepth 10000 in
set_option maxHeartbeats 500000 in
lemma scalar_prod (a W lo hi J:ℕ) (ha:0<a) (hJ:0<J) (hlo:lo≤ hi)
    (M x:ℝ) (hM:(a:ℝ)≤ M) (hx1:(lo:ℝ)/D≤ x) (hx2:x≤(hi:ℝ)/D)
    (hW:(List.range (4*a)).all (fun i=>get 32 W i==z7r a (i+1))=true):
    ‖∏ k∈Icc 1 (4*a),centered (p M k) ((k:ℝ)^2*(2*Real.pi*x))‖≤
      Real.exp (-(scalar z76 z8a W (4*a) J lo hi:ℝ)/(2*Q)):= by
  have hPoint (k:ℕ) (hk:k∈Icc 1 (4*a)):
      ‖centered (p M k) ((k:ℝ)^2*(2*Real.pi*x))‖≤
        Real.exp (-(valTerm W lo hi J k:ℝ)/(2*Q)):= by
    have hk1:1≤ k:=(mem_Icc.mp hk).1
    have hk2:k≤ 4*a:=(mem_Icc.mp hk).2
    have hweight:=weight_lookup a W k ha hk1 hk2 M hM hW
    have hweight1: (get 32 W (k-1):ℝ)/Q≤ 1:= by
      apply hweight.trans
      nlinarith [sq_nonneg (2*p M k-1)]
    have hLev: level lo hi k J≤ J:= Z1j.level_le _ _ _ _
    have hj: level lo hi k J*256/J≤ 256:= by
      apply Nat.div_le_of_le_mul
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right 256 hLev
    have hjR: ((level lo hi k J*256/J:ℕ):ℝ)/512≤(level lo hi k J:ℝ)/(2*J):= by
      have hfloor: ((level lo hi k J*256/J:ℕ):ℝ)≤(level lo hi k J:ℝ)*256/(J:ℝ):= by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using floor_le (level lo hi k J*256) J hJ
      apply (div_le_iff₀ (by norm_num:(0:ℝ)<512)).mpr
      calc
        _ ≤ (level lo hi k J:ℝ)*256/(J:ℝ):= hfloor
        _ = _:= by field_simp <;> ring
    have hδ: (level lo hi k J:ℝ)/(2*J)≤ 1/2:= by
      apply (div_le_iff₀ (by positivity:(0:ℝ)<2*J)).mpr
      have hR: (level lo hi k J:ℝ)≤ J:= by exact_mod_cast hLev
      linarith
    have hs: Real.sin (Real.pi*((level lo hi k J*256/J:ℕ):ℝ)/512)^2≤
      Real.sin (Real.pi*(level lo hi k J:ℝ)/(2*J))^2:= by
      rw [mul_div_assoc,mul_div_assoc]
      apply pow_le_pow_left₀
      · exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left (hjR.trans hδ) Real.pi_pos.le,Real.pi_pos])
      · apply Real.sin_le_sin_of_le_of_le_pi_div_two
        · linarith [show 0≤ Real.pi*(((level lo hi k J*256/J:ℕ):ℝ)/512) by positivity,Real.pi_pos]
        · nlinarith only [mul_le_mul_of_nonneg_left hδ Real.pi_pos.le]
        · exact mul_le_mul_of_nonneg_left hjR Real.pi_pos.le
    have hmod:=Z25.level_sound lo hi k J hJ hlo x hx1 hx2
    have hSin:=hs.trans hmod
    rw [show Real.pi*(k:ℝ)^2*x=(k:ℝ)^2*(2*Real.pi*x)/2 by ring] at hSin
    exact term_bound W k _ hj hweight1 _ _ (p_pos _ _).le ((p_half _ _).trans (by norm_num)) hweight hSin
  rw [norm_prod]
  calc
    _ ≤ ∏ k∈Icc 1 (4*a),Real.exp (-(valTerm W lo hi J k:ℝ)/(2*Q)):=
      prod_le_prod (fun _ _=>norm_nonneg _) hPoint
    _ = Real.exp (-(∑ k∈Icc 1 (4*a),(valTerm W lo hi J k:ℝ))/(2*Q)):= by
      rw [←Real.exp_sum]; congr 1; rw [←sum_neg_distrib,sum_div]
    _ ≤ _:= by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [neg_le_neg_iff]
      have h:=scalar_le_sum W lo hi J (4*a)
      rw [Z26.sum_shift]
      exact_mod_cast h
end
end Z2m
namespace Z2l
open Real Finset Complex Z2r Z2u Z2f Z2m
open Z2j Z2a Z1s Z1t
noncomputable section
def scaled (M:ℝ) (K:ℕ) (x:ℝ):ℝ:=
  4*Real.pi*M^4*Real.sqrt M*‖G M K (2*Real.pi*x)‖
lemma full_prod_le (M θ:ℝ) (N K:ℕ) (h:N≤ K):
    ‖∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*θ)‖≤
    ‖∏ k∈Icc 1 N,centered (p M k) ((k:ℝ)^2*θ)‖:= by
  simp only [norm_prod]
  apply Finset.prod_le_prod_of_subset_of_le_one
  · intro k hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans h⟩
  · intro k hk
    exact norm_nonneg _
  · intro k hk hn
    exact centered_norm _ _ (p_pos _ _).le ((p_half _ _).trans (by norm_num))
set_option maxHeartbeats 500000 in
lemma z75 (a W N lo hi K:ℕ) (ha:0<a) (hlo:lo≤ hi)
    (M x:ℝ) (hM:(a:ℝ)≤ M) (hK:4*a≤ K) (hx1:(lo:ℝ)/D≤ x) (hx2:x≤(hi:ℝ)/D)
    (hN:4*Real.pi*M^4*Real.sqrt M≤ N)
    (hW:(List.range (4*a)).all (fun i=>get 32 W i==z7r a (i+1))=true):
    scaled M K x≤(rate z76 z8a W a N lo hi:ℝ)/R:= by
  have hx0:0≤ x:= (by positivity:(0:ℝ)≤(lo:ℝ)/D).trans hx1
  have hp:= (full_prod_le M (2*Real.pi*x) (4*a) K hK).trans
    (scalar_prod a W lo hi 256 ha (by decide) hlo M x hM hx1 hx2 hW)
  have hf:= factor_sound a hi ha M x hM hx0 hx2
  unfold scaled Z2a.G
  change 4*Real.pi*M^4*Real.sqrt M*‖factor M (2*Real.pi*x) * ∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*(2*Real.pi*x))‖≤ _
  rw [norm_mul]
  calc
    _ ≤ (N:ℝ)*(((factorInt a hi:ℝ)/Q)*
      Real.exp (-(scalar z76 z8a W (4*a) 256 lo hi:ℝ)/(2*Q))):=
      mul_le_mul hN (mul_le_mul hf hp (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = (N:ℝ)*((factorInt a hi:ℝ)/Q)*Real.exp (-(scalar z76 z8a W (4*a) 256 lo hi:ℝ)/(2*Q)):= by ring
    _ ≤ _:= normRate_sound N (factorInt a hi) _
end
end Z2l
namespace Zk
open Set MeasureTheory Finset Z2r
open scoped Interval
noncomputable section
def cost (r:ℕ→ℕ→ℝ) (xs:List ℕ):ℝ:=
  ((pairs xs).map (fun p=>r p.1 p.2*((p.2:ℝ)-p.1))).sum
lemma cost_cons (r:ℕ→ℕ→ℝ) (a b:ℕ) (xs:List ℕ):
    cost r (a::b::xs)=r a b*((b:ℝ)-a)+cost r (b::xs):= by rfl
set_option maxHeartbeats 500000 in
lemma cell_integral (f:ℝ→ℝ) (r:ℕ→ℕ→ℝ) (a b:ℕ) (xs:List ℕ) (hf:Continuous f)
    (hhead:xs.head?=some a) (hlast:xs.getLast?=some b)
    (hm:∀ p∈pairs xs,p.1≤ p.2)
    (hpt:∀ p∈pairs xs,∀ x∈Icc ((p.1:ℝ)/D) ((p.2:ℝ)/D),f x≤ r p.1 p.2):
    (∫ x in (a:ℝ)/D..(b:ℝ)/D,f x)≤ cost r xs/D:= by
  induction xs generalizing a b with
  | nil => simp at hhead
  | cons c xs ih =>
    have ha:c=a:= by simpa using hhead
    subst a
    cases xs with
    | nil =>
      have hb:c=b:=by simpa using hlast
      subst b
      simp [cost,pairs]
    | cons d xs =>
      have hcd:c≤ d:= hm (c,d) (by simp [pairs])
      have hh:(c:ℝ)/D≤(d:ℝ)/D:= div_le_div_of_nonneg_right (by exact_mod_cast hcd) (by positivity)
      have hconst:IntervalIntegrable (fun _: ℝ=>r c d) volume ((c:ℝ)/D) ((d:ℝ)/D):= continuous_const.intervalIntegrable _ _
      have hup:=intervalIntegral.integral_mono_on hh (hf.intervalIntegrable _ _) hconst (hpt (c,d) (by simp[pairs]))
      have h1: (∫ x in (c:ℝ)/D..(d:ℝ)/D,f x)≤ r c d*((d:ℝ)-c)/D:= by
        rw [intervalIntegral.integral_const,smul_eq_mul] at hup
        convert hup using 1 <;> ring
      have h': (d::xs).getLast?=some b:= by simpa using hlast
      have h2:=ih d b rfl h' (fun p hp=>hm p (by simp [pairs,hp])) (fun p hp=>hpt p (by simp[pairs,hp]))
      rw [cost_cons,add_div,←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ((c:ℝ)/D) ((d:ℝ)/D)) (hf.intervalIntegrable ((d:ℝ)/D) ((b:ℝ)/D))]
      exact add_le_add h1 h2
lemma cellCost_cast (ss hl w a N:ℕ) (xs:List ℕ) (hm:∀ p∈pairs xs,p.1≤ p.2):
    (zg ss hl w a N xs:ℝ)=cost (fun l h=>(rate ss hl w a N l h:ℝ)) xs:= by
  have helper (ps:List (ℕ×ℕ)) (init:ℕ) (hm:∀ p∈ps,p.1≤ p.2):
    ((ps.foldl (fun s p=>s+rate ss hl w a N p.1 p.2*(p.2-p.1)) init:ℕ):ℝ)=
      (init:ℝ)+(ps.map (fun p=>(rate ss hl w a N p.1 p.2:ℝ)*((p.2:ℝ)-p.1))).sum:= by
    induction ps generalizing init with
    | nil => simp
    | cons p ps ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons]
      rw [ih _ (fun t ht=>hm t (by simp[ht])),Nat.cast_add,Nat.cast_mul,Nat.cast_sub (hm p (by simp))]
      ring
  unfold zg cost
  rw [helper _ _ hm]
  norm_num
lemma valid_bound (f:ℝ→ℝ) (ss hl w a N cut width:ℕ) (p:ℕ×List ℕ)
    (hf:Continuous f) (hv:z7q cut width p=true)
    (hpt:∀ t∈pairs p.2,∀ x∈Icc ((t.1:ℝ)/D) ((t.2:ℝ)/D),f x≤(rate ss hl w a N t.1 t.2:ℝ)):
    (∫ x in ((max cut (p.1*width):ℕ):ℝ)/D..(((p.1+1)*width:ℕ):ℝ)/D,f x)≤(zg ss hl w a N p.2:ℝ)/D:= by
  unfold z7q at hv
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at hv
  have h:= cell_integral f (fun l h=>(rate ss hl w a N l h:ℝ)) _ _ p.2 hf hv.1.1 hv.1.2 hv.2 hpt
  rw [cellCost_cast _ _ _ _ _ _ hv.2]
  exact h
end
end Zk
namespace Zl
open Finset Set MeasureTheory Z2r Zk
open scoped Interval
noncomputable section
lemma partition_sum (f:ℝ→ℝ) (pts:ℕ→ℝ) (N:ℕ) (hf:Continuous f):
    (∫ x in pts 0..pts N,f x)=∑ j∈range N,∫ x in pts j..pts (j+1),f x:= by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),ih,sum_range_succ]
def pts (cut j:ℕ):ℝ:= ((max cut (j*256):ℕ):ℝ)/D
lemma pts_mono (cut:ℕ): Monotone (pts cut):= by
  intro i j hij
  unfold pts
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (max_le_max_left _ (Nat.mul_le_mul_right 256 hij))
lemma pts_zero (cut:ℕ): pts cut 0=(cut:ℝ)/D:= by simp [pts]
lemma pts_last (cut:ℕ) (hc:cut≤ D/2): pts cut 32768=1/2:= by
  unfold pts
  rw [max_eq_right (by omega)]
  norm_num[D]
lemma widths_sum (pp:ℕ→ℝ) (N:ℕ): (∑ j∈range N,(pp (j+1)-pp j))=pp N-pp 0:= by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; ring
set_option maxHeartbeats 500000 in
lemma partition_cost (f:ℝ→ℝ) (cut:ℕ) (hc:cut≤ D/2) (hf:Continuous f)
    (bad:Finset ℕ) (hbad:bad⊆range 32768) (bulk:ℝ) (hb:0≤ bulk)
    (hgood:∀ j∈range 32768,j∉bad→cut≤(j+1)*256→∀ x∈Icc (pts cut j) (pts cut (j+1)),f x≤ bulk)
    (C:ℝ) (hcost:(∑ j∈bad,∫ x in pts cut j..pts cut (j+1),f x)≤ C):
    (∫ x in (cut:ℝ)/D..1/2,f x)≤ C+bulk/2:= by
  let N:=32768
  let pp:=pts cut
  have hp:=partition_sum f pp N hf
  have hstart:pp 0=(cut:ℝ)/D:=pts_zero cut
  have hlast:pp N=1/2:=pts_last cut hc
  rw [hstart,hlast] at hp
  rw [hp,←Finset.sum_sdiff hbad]
  have hwidth: ∑ j∈range N \ bad,(pp (j+1)-pp j)≤ 1/2:= by
    calc
      _ ≤ ∑ j∈range N,(pp (j+1)-pp j):= by
        apply sum_le_sum_of_subset_of_nonneg sdiff_subset
        intro j hj hn; exact sub_nonneg.mpr ((pts_mono cut) (Nat.le_succ j))
      _ = pp N-pp 0:= widths_sum pp N
      _ ≤ 1/2:= by
        have h0: 0≤ pp 0:= by
          change 0≤((max cut (0*256):ℕ):ℝ)/(D:ℝ)
          exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        exact (sub_le_self (pp N) h0).trans_eq hlast
  have hbound: ∑ j∈range N \ bad,(∫ x in pp j..pp (j+1),f x)≤ bulk/2:= by
    calc
      _ ≤ ∑ j∈range N \ bad,bulk*(pp (j+1)-pp j):= by
        apply sum_le_sum
        intro j hj
        obtain ⟨hj1,hj2⟩:=mem_sdiff.mp hj
        by_cases hcut:cut≤(j+1)*256
        · have hmono:=intervalIntegral.integral_mono_on (μ:=volume) ((pts_mono cut) (Nat.le_succ j)) (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (hgood j hj1 hj2 hcut)
          simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hmono
        · have he:pp j=pp (j+1):= by
            dsimp [pp,pts]
            rw [max_eq_left (by omega),max_eq_left (by omega)]
          rw [he,intervalIntegral.integral_same,sub_self,mul_zero]
      _ = bulk*(∑ j∈range N \ bad,(pp (j+1)-pp j)):= by rw [Finset.mul_sum]
      _ ≤ bulk*(1/2):= mul_le_mul_of_nonneg_left hwidth hb
      _ = _:= by ring
  linarith only [hbound,hcost]
lemma cost_cell (f:ℝ→ℝ) (ss hl w a N cut:ℕ) (p:ℕ×List ℕ)
    (hf:Continuous f) (hv:z7q cut 256 p=true) (hEnd:cut≤(p.1+1)*256)
    (hpt:∀ t∈pairs p.2,∀ x∈Icc ((t.1:ℝ)/D) ((t.2:ℝ)/D),f x≤(rate ss hl w a N t.1 t.2:ℝ)):
    (∫ x in pts cut p.1..pts cut (p.1+1),f x)≤(zg ss hl w a N p.2:ℝ)/D:= by
  unfold pts
  rw [max_eq_right hEnd]
  exact valid_bound f ss hl w a N cut 256 p hf hv hpt
set_option maxHeartbeats 500000 in
lemma list_cost (f:ℝ→ℝ) (ss hl w a N cut:ℕ) (data:List (ℕ×List ℕ))
    (hf:Continuous f) (hv:∀ p∈data,z7q cut 256 p=true)
    (hEnd:∀ p∈data,cut≤(p.1+1)*256)
    (hpt:∀ p∈data,∀ t∈pairs p.2,∀ x∈Icc ((t.1:ℝ)/D) ((t.2:ℝ)/D),f x≤(rate ss hl w a N t.1 t.2:ℝ)):
    ((data.map fun p=>∫ x in pts cut p.1..pts cut (p.1+1),f x).sum)≤
      ((data.foldl (fun n p=>n+zg ss hl w a N p.2) 0:ℕ):ℝ)/D:= by
  have he (data:List (ℕ×List ℕ)) (n:ℕ):
      data.foldl (fun n p=>n+zg ss hl w a N p.2) n =
      n+(data.map (fun p=>zg ss hl w a N p.2)).sum:= by
    induction data generalizing n with
    | nil => simp
    | cons p data ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons]
      rw [ih]
      omega
  rw [he,zero_add]
  induction data with
  | nil => simp
  | cons p data ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    apply add_le_add
    · exact cost_cell f ss hl w a N cut p hf (hv p (by simp)) (hEnd p (by simp)) (hpt p (by simp))
    · exact ih (fun p hp=>hv p (by simp [hp])) (fun p hp=>hEnd p (by simp [hp])) (fun p hp=>hpt p (by simp [hp]))
end
end Zl
namespace Z1i
open Real Complex Finset Z2r Z2u Z1f Z1j Z2m
open Z2j Z2a Z1s Z2z Z2l Z2f
noncomputable section
set_option maxHeartbeats 500000 in
lemma local_term_bound (a W start j k:ℕ) (ha:0<a) (hk:1≤ k) (hk':k≤ 4*a)
    (M x:ℝ) (hM:(a:ℝ)≤ M) (hx1:(((start+j)*256:ℕ):ℝ)/D≤ x)
    (hx2:x≤(((start+j+1)*256:ℕ):ℝ)/D)
    (hW:(List.range (4*a)).all (fun i=>get 32 W i==z7r a (i+1))=true):
    ‖centered (p M k) ((k:ℝ)^2*(2*Real.pi*x))‖≤
      Real.exp (-(localTerm z76 z8a W start k j:ℝ)/(2*Q)):= by
  let lo:ℕ:=(start+j)*256
  let hi:ℕ:=(start+j+1)*256
  let v:=level lo hi k 32
  have hL:lo≤ hi:=by dsimp [lo,hi]; omega
  have hlev:v≤ 32:=level_le lo hi k 32
  have hj:v*256/32≤ 256:=by omega
  have he:v*256/32=8*v:=by omega
  have hmod:=Z25.level_sound lo hi k 32 (by decide) hL x hx1 hx2
  have hs: Real.sin (Real.pi*((v*256/32:ℕ):ℝ)/512)^2 ≤ Real.sin ((k:ℝ)^2*(2*Real.pi*x)/2)^2:= by
    rw [he,Nat.cast_mul]
    norm_num only [Nat.cast_ofNat] at hmod ⊢
    have harg: Real.pi*(8*(v:ℝ))/512=Real.pi*(v:ℝ)/(2*32):= by ring
    rw [harg,show (k:ℝ)^2*(2*Real.pi*x)/2=Real.pi*(k:ℝ)^2*x by ring]
    simpa only [show (2*32:ℝ)=64 by norm_num] using hmod
  have hweight:=weight_lookup a W k ha hk hk' M hM hW
  have hweight1: (get 32 W (k-1):ℝ)/Q≤ 1:= hweight.trans (by nlinarith [sq_nonneg (2*p M k-1)])
  exact term_bound W k _ hj hweight1 _ _ (p_pos _ _).le ((p_half _ _).trans (by norm_num)) hweight hs
set_option maxHeartbeats 500000 in
lemma packed_rate (a W norm start j K T:ℕ) (ha:0<a) (ha160:160≤ 4*a)
    (M x:ℝ) (hM:(a:ℝ)≤ M) (hK:160≤ K) (hx1:(((start+j)*256:ℕ):ℝ)/D≤ x)
    (hx2:x≤(((start+j+1)*256:ℕ):ℝ)/D)
    (hN:4*Real.pi*M^4*Real.sqrt M≤ norm)
    (hW:(List.range (4*a)).all (fun i=>get 32 W i==z7r a (i+1))=true)
    (hT:T≤ localSum z76 z8a W start 160 j):
    scaled M K x≤(normRate norm (2*Q) T:ℝ)/R:= by
  have hprod: ‖∏ k∈Icc 1 160,centered (p M k) ((k:ℝ)^2*(2*Real.pi*x))‖≤ Real.exp (-(T:ℝ)/(2*Q)):= by
    rw [norm_prod]
    calc
      _ ≤ ∏ k∈Icc 1 160,Real.exp (-(localTerm z76 z8a W start k j:ℝ)/(2*Q)):= by
        apply prod_le_prod (fun _ _=>norm_nonneg _)
        intro k hk
        exact local_term_bound a W start j k ha (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans ha160) M x hM hx1 hx2 hW
      _ = Real.exp (-(∑ k∈Icc 1 160,(localTerm z76 z8a W start k j:ℝ))/(2*Q)):= by rw [←Real.exp_sum]; congr 1; rw [←sum_neg_distrib,sum_div]
      _ ≤ _:= by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [neg_le_neg_iff,Z26.sum_shift]
        unfold localSum at hT
        exact_mod_cast hT
  have hp:= (full_prod_le M (2*Real.pi*x) 160 K hK).trans hprod
  have hf: ‖1-(r M:ℂ)*Z1m.E (2*Real.pi*x)‖≤ 2:= by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Z1t.r_pos M).le,Z1s.E_norm,mul_one]
    linarith [Z1t.r_le_one M]
  unfold scaled Z2a.G
  rw [norm_mul]
  calc
    _ ≤ (norm:ℝ)*(2*Real.exp (-(T:ℝ)/(2*Q))):=
      by
        have hmul: ‖1-(r M:ℂ)*Z1m.E (2*Real.pi*x)‖*‖∏ k∈Icc 1 K,centered (p M k) ((k:ℝ)^2*(2*Real.pi*x))‖≤2*Real.exp (-(T:ℝ)/(2*Q)):=
          mul_le_mul hf hp (norm_nonneg _) (by norm_num)
        exact mul_le_mul hN hmul (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg _)
    _ = (norm:ℝ)*(((2*Q:ℕ):ℝ)/Q)*Real.exp (-(T:ℝ)/(2*Q)):= by
      rw [show ((2*Q:ℕ):ℝ)/Q=2 by push_cast; field_simp]
      ring
    _ ≤ _:= normRate_sound norm (2*Q) T
end
end Z1i
namespace Z1c
open Z2r Z2u
def bad0:List Nat:= [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,1770,1771,1818,1819,2259,2260,2338,2339,2340,3118,3119,3120,3121,3122,3272,3273,3274,3275,3276]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6j: z2 z76 z8a w64 12 0 256 160 32 803851250 = z73 bad0:= by decide +kernel
def bad1:List Nat:= [819,820,821,822,941,942,943,944,945,946,947,948,1217,1218,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1753,1754,2926,2927,2928,2988,2989,3183,3184,3185,3186,4089,4090,4091,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6k: z2 z76 z8a w64 12 4096 256 160 32 803851250 = z73 bad1:= by decide +kernel
def bad2:List Nat:= [846,847,848,3106,3107,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6o: z2 z76 z8a w64 12 8192 256 160 32 803851250 = z73 bad2:= by decide +kernel
def bad3:List Nat:= [0,1,2,3,4,5,6,7,8,110,111,192,193,194,195,196,586,587,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,1270,1271,1359,1360,1361,1362,1363,1364,1365,2274,2275,2276,2277,2278,2730,2731,2732,2733,2832,2833,2834,2835,2836,2837,2838,2839,2923,2924,3314,3315,3316,3317,3530,3531,3652,3653,4074,4075,4076,4077,4078,4079,4080,4081,4082,4083,4084,4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6p: z2 z76 z8a w64 12 12288 256 160 32 803851250 = z73 bad3:= by decide +kernel
def bad4:List Nat:= [0,1,2,1328,1362,1363,1364,1365,3099,3100,3641,3642,3777,3778,3779,3780,3781,3782,3783,3784,3954,3955,4087,4088,4089,4090,4091,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6q: z2 z76 z8a w64 12 16384 256 160 32 803851250 = z73 bad4:= by decide +kernel
def bad5:List Nat:= [0,1,582,583,584,774,775,815,816,817,818,819,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,3183,3184]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6r: z2 z76 z8a w64 12 20480 256 160 32 803851250 = z73 bad5:= by decide +kernel
def bad6:List Nat:= [3763,3764]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6s: z2 z76 z8a w64 12 24576 256 160 32 803851250 = z73 bad6:= by decide +kernel
def bad7:List Nat:= [452,453,454,455,456,705,706,814,815,816,817,818]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6u: z2 z76 z8a w64 12 28672 256 160 32 803851250 = z73 bad7:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bulk_check: normRate 2525376858 (2*Q) 803851250 = 13107:= by decide +kernel
end Z1c
namespace Z1d
open Z2r Z2u
def bad0:List Nat:= [0,1,2,3,4,5,6,7,8,9,10,11,1771,3119,3120,3121,3273,3274,3275,3276]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6j: z2 z76 z8a w70 12 0 256 160 32 833178761 = z73 bad0:= by decide +kernel
def bad1:List Nat:= [819,820,821,942,943,944,945,946,947,1217,1358,1359,1360,1361,1362,1363,1364,1365,3184,3185,4091,4092,4093,4094]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6k: z2 z76 z8a w70 12 4096 256 160 32 833178761 = z73 bad1:= by decide +kernel
def bad2:List Nat:= [847,3107,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6o: z2 z76 z8a w70 12 8192 256 160 32 833178761 = z73 bad2:= by decide +kernel
def bad3:List Nat:= [0,1,2,3,4,5,6,110,193,194,195,814,815,816,817,818,819,820,821,822,823,824,1361,1362,1363,1364,1365,2275,2276,2277,2731,2732,2833,2834,2835,2836,2837,2838,3314,3315,3316,3317,3653,4080,4081,4082,4083,4084,4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6p: z2 z76 z8a w70 12 12288 256 160 32 833178761 = z73 bad3:= by decide +kernel
def bad4:List Nat:= [0,1,1328,1363,1364,3778,3779,3780,3781,3782,3783,4089,4090,4091,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6q: z2 z76 z8a w70 12 16384 256 160 32 833178761 = z73 bad4:= by decide +kernel
def bad5:List Nat:= [0,816,817,818,1357,1358,1359,1360,1361,1362,1363,3184]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6r: z2 z76 z8a w70 12 20480 256 160 32 833178761 = z73 bad5:= by decide +kernel
def bad6:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6s: z2 z76 z8a w70 12 24576 256 160 32 833178761 = z73 bad6:= by decide +kernel
def bad7:List Nat:= [453,454,706,816,817,818]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6u: z2 z76 z8a w70 12 28672 256 160 32 833178761 = z73 bad7:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bulk_check: normRate 6050210285 (2*Q) 833178761 = 13107:= by decide +kernel
end Z1d
namespace Z1e
open Z2r Z2u
def bad0:List Nat:= [0,1,2,3,4,5,6,3120]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6j: z2 z76 z8a w85 12 0 256 160 32 872124727 = z73 bad0:= by decide +kernel
def bad1:List Nat:= [944,945,946,1362,1363,1364,1365,4094]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6k: z2 z76 z8a w85 12 4096 256 160 32 872124727 = z73 bad1:= by decide +kernel
def bad2:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6o: z2 z76 z8a w85 12 8192 256 160 32 872124727 = z73 bad2:= by decide +kernel
def bad3:List Nat:= [0,1,2,3,194,816,817,818,819,820,821,1363,1364,2834,2835,2836,3315,3316,4088,4089,4090,4091,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6p: z2 z76 z8a w85 12 12288 256 160 32 872124727 = z73 bad3:= by decide +kernel
def bad4:List Nat:= [0,3779,3780,3781,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6q: z2 z76 z8a w85 12 16384 256 160 32 872124727 = z73 bad4:= by decide +kernel
def bad5:List Nat:= [1361,1362,1363]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6r: z2 z76 z8a w85 12 20480 256 160 32 872124727 = z73 bad5:= by decide +kernel
def bad6:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6s: z2 z76 z8a w85 12 24576 256 160 32 872124727 = z73 bad6:= by decide +kernel
def bad7:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6u: z2 z76 z8a w85 12 28672 256 160 32 872124727 = z73 bad7:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bulk_check: normRate 19304213649 (2*Q) 872124727 = 13107:= by decide +kernel
end Z1e
namespace Z19
open Z2r Z2u
def bad0:List Nat:= [0,1,2,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6j: z2 z76 z8a w110 12 0 256 160 32 915923829 = z73 bad0:= by decide +kernel
def bad1:List Nat:= [944,945,1363,1364,1365]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6k: z2 z76 z8a w110 12 4096 256 160 32 915923829 = z73 bad1:= by decide +kernel
def bad2:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6o: z2 z76 z8a w110 12 8192 256 160 32 915923829 = z73 bad2:= by decide +kernel
def bad3:List Nat:= [0,1,817,818,819,820,1364,2835,2836,4091,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6p: z2 z76 z8a w110 12 12288 256 160 32 915923829 = z73 bad3:= by decide +kernel
def bad4:List Nat:= [0,3780,3781,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6q: z2 z76 z8a w110 12 16384 256 160 32 915923829 = z73 bad4:= by decide +kernel
def bad5:List Nat:= [1363]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6r: z2 z76 z8a w110 12 20480 256 160 32 915923829 = z73 bad5:= by decide +kernel
def bad6:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6s: z2 z76 z8a w110 12 24576 256 160 32 915923829 = z73 bad6:= by decide +kernel
def bad7:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6u: z2 z76 z8a w110 12 28672 256 160 32 915923829 = z73 bad7:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bulk_check: normRate 71172588822 (2*Q) 915923829 = 13107:= by decide +kernel
end Z19
namespace Z1a
open Z2r Z2u
def bad0:List Nat:= [0,1,2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6j: z2 z76 z8a w147 12 0 256 160 32 948186107 = z73 bad0:= by decide +kernel
def bad1:List Nat:= [945,1364]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6k: z2 z76 z8a w147 12 4096 256 160 32 948186107 = z73 bad1:= by decide +kernel
def bad2:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6o: z2 z76 z8a w147 12 8192 256 160 32 948186107 = z73 bad2:= by decide +kernel
def bad3:List Nat:= [0,818,819,820,2835,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6p: z2 z76 z8a w147 12 12288 256 160 32 948186107 = z73 bad3:= by decide +kernel
def bad4:List Nat:= [0,3780,3781,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6q: z2 z76 z8a w147 12 16384 256 160 32 948186107 = z73 bad4:= by decide +kernel
def bad5:List Nat:= [1364]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6r: z2 z76 z8a w147 12 20480 256 160 32 948186107 = z73 bad5:= by decide +kernel
def bad6:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6s: z2 z76 z8a w147 12 24576 256 160 32 948186107 = z73 bad6:= by decide +kernel
def bad7:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6u: z2 z76 z8a w147 12 28672 256 160 32 948186107 = z73 bad7:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bulk_check: normRate 186082653079 (2*Q) 948186107 = 13107:= by decide +kernel
end Z1a
namespace Z1b
open Z2r Z2u
def bad0:List Nat:= [0,1,2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6j: z2 z76 z8a w182 12 0 256 160 32 980225248 = z73 bad0:= by decide +kernel
def bad1:List Nat:= [945,1364]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6k: z2 z76 z8a w182 12 4096 256 160 32 980225248 = z73 bad1:= by decide +kernel
def bad2:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6o: z2 z76 z8a w182 12 8192 256 160 32 980225248 = z73 bad2:= by decide +kernel
def bad3:List Nat:= [0,818,819,2835,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6p: z2 z76 z8a w182 12 12288 256 160 32 980225248 = z73 bad3:= by decide +kernel
def bad4:List Nat:= [0,3780,3781,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6q: z2 z76 z8a w182 12 16384 256 160 32 980225248 = z73 bad4:= by decide +kernel
def bad5:List Nat:= [1364]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6r: z2 z76 z8a w182 12 20480 256 160 32 980225248 = z73 bad5:= by decide +kernel
def bad6:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6s: z2 z76 z8a w182 12 24576 256 160 32 980225248 = z73 bad6:= by decide +kernel
def bad7:List Nat:= []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z6u: z2 z76 z8a w182 12 28672 256 160 32 980225248 = z73 bad7:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bulk_check: normRate 483288438055 (2*Q) 980225248 = 13107:= by decide +kernel
end Z1b
namespace Zc
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[195,210,225,240,256]),(1,[256,272,288,320,352,384,448,512]),(2,[512,640,768]),(3,[768,1024]),(4,[1024,1280]),(5,[1280,1536]),(6,[1536,1792]),(7,[1792,2048]),(8,[2048,2304]),(9,[2304,2560]),(10,[2560,2816]),(11,[2816,3072]),(12,[3072,3328]),(13,[3328,3584]),(14,[3584,3840]),(15,[3840,4096]),(1770,[453120,453376]),(1771,[453376,453632]),(1818,[465408,465664]),(1819,[465664,465920]),(2259,[578304,578560]),(2260,[578560,578816]),(2338,[598528,598784]),(2339,[598784,599040]),(2340,[599040,599296])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 195 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0 zh) = 863285490261:= by decide +kernel
def zk:List (Nat×List Nat):= [(3118,[798208,798464]),(3119,[798464,798720]),(3120,[798720,798976]),(3121,[798976,799232]),(3122,[799232,799488]),(3272,[837632,837888]),(3273,[837888,838144]),(3274,[838144,838400]),(3275,[838400,838656]),(3276,[838656,838912]),(4915,[1258240,1258496]),(4916,[1258496,1258752]),(4917,[1258752,1259008]),(4918,[1259008,1259264]),(5037,[1289472,1289728]),(5038,[1289728,1289984]),(5039,[1289984,1290240]),(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5042,[1290752,1291008]),(5043,[1291008,1291264]),(5044,[1291264,1291520]),(5313,[1360128,1360384]),(5314,[1360384,1360640]),(5452,[1395712,1395968])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 195 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0 zk) = 347364096:= by decide +kernel
def zn:List (Nat×List Nat):= [(5453,[1395968,1396224]),(5454,[1396224,1396480]),(5455,[1396480,1396736]),(5456,[1396736,1396992]),(5457,[1396992,1397248]),(5458,[1397248,1397504]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(5462,[1398272,1398528]),(5849,[1497344,1497600]),(5850,[1497600,1497856]),(7022,[1797632,1797888]),(7023,[1797888,1798144]),(7024,[1798144,1798400]),(7084,[1813504,1813760]),(7085,[1813760,1814016]),(7279,[1863424,1863680]),(7280,[1863680,1863936]),(7281,[1863936,1864192]),(7282,[1864192,1864448]),(8185,[2095360,2095616]),(8186,[2095616,2095872]),(8187,[2095872,2096128]),(8188,[2096128,2096384])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zp: zn.all (z7q 195 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zo: (List.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0 zn) = 565672448:= by decide +kernel
def zq:List (Nat×List Nat):= [(8189,[2096384,2096640]),(8190,[2096640,2096896]),(8191,[2096896,2097152]),(9038,[2313728,2313984]),(9039,[2313984,2314240]),(9040,[2314240,2314496]),(11298,[2892288,2892544]),(11299,[2892544,2892800]),(12286,[3145216,3145472]),(12287,[3145472,3145728]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(12290,[3146240,3146496]),(12291,[3146496,3146752]),(12292,[3146752,3147008]),(12293,[3147008,3147264]),(12294,[3147264,3147520]),(12295,[3147520,3147776]),(12296,[3147776,3148032]),(12398,[3173888,3174144]),(12399,[3174144,3174400]),(12480,[3194880,3195136]),(12481,[3195136,3195392]),(12482,[3195392,3195648]),(12483,[3195648,3195904])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zs: zq.all (z7q 195 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zr: (List.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0 zq) = 2962408448:= by decide +kernel
def zt:List (Nat×List Nat):= [(12484,[3195904,3196160]),(12874,[3295744,3296000]),(12875,[3296000,3296256]),(13100,[3353600,3353856]),(13101,[3353856,3354112]),(13102,[3354112,3354368]),(13103,[3354368,3354624]),(13104,[3354624,3354880]),(13105,[3354880,3355136]),(13106,[3355136,3355264,3355328,3355392]),(13107,[3355392,3355456,3355520,3355584,3355648]),(13108,[3355648,3355776,3355904]),(13109,[3355904,3356160]),(13110,[3356160,3356416]),(13111,[3356416,3356672]),(13112,[3356672,3356928]),(13113,[3356928,3357184]),(13114,[3357184,3357440]),(13558,[3470848,3471104]),(13559,[3471104,3471360]),(13647,[3493632,3493888]),(13648,[3493888,3494144]),(13649,[3494144,3494400]),(13650,[3494400,3494656]),(13651,[3494656,3494912])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zv: zt.all (z7q 195 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zu: (List.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0 zt) = 143015242304:= by decide +kernel
def zw:List (Nat×List Nat):= [(13652,[3494912,3495168]),(13653,[3495168,3495424]),(14562,[3727872,3728128]),(14563,[3728128,3728384]),(14564,[3728384,3728640]),(14565,[3728640,3728896]),(14566,[3728896,3729152]),(15018,[3844608,3844864]),(15019,[3844864,3845120]),(15020,[3845120,3845376]),(15021,[3845376,3845632]),(15120,[3870720,3870976]),(15121,[3870976,3871232]),(15122,[3871232,3871488]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(15125,[3872000,3872256]),(15126,[3872256,3872512]),(15127,[3872512,3872768]),(15211,[3894016,3894272]),(15212,[3894272,3894528]),(15602,[3994112,3994368]),(15603,[3994368,3994624]),(15604,[3994624,3994880]),(15605,[3994880,3995136])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zy: zw.all (z7q 195 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zx: (List.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0 zw) = 1074341632:= by decide +kernel
def zz:List (Nat×List Nat):= [(15818,[4049408,4049664]),(15819,[4049664,4049920]),(15940,[4080640,4080896]),(15941,[4080896,4081152]),(16362,[4188672,4188928]),(16363,[4188928,4189184]),(16364,[4189184,4189440]),(16365,[4189440,4189696]),(16366,[4189696,4189952]),(16367,[4189952,4190208]),(16368,[4190208,4190464]),(16369,[4190464,4190720]),(16370,[4190720,4190976]),(16371,[4190976,4191232]),(16372,[4191232,4191488]),(16373,[4191488,4191744]),(16374,[4191744,4192000]),(16375,[4192000,4192256]),(16376,[4192256,4192512]),(16377,[4192512,4192768]),(16378,[4192768,4193024]),(16379,[4193024,4193152,4193280]),(16380,[4193280,4193408,4193472,4193536]),(16381,[4193536,4193600,4193632,4193664,4193696,4193728,4193760,4193792]),(16382,[4193792,4193808,4193824,4193840,4193856,4193872,4193888,4193904,4193920,4193936,4193952,4193968,4193984,4194000,4194016,4194032,4194048])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11: zz.all (z7q 195 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10: (List.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0 zz) = 1312507885472:= by decide +kernel
def z12:List (Nat×List Nat):= [(16383,[4194048,4194064,4194080,4194096,4194112,4194144,4194176,4194208,4194240,4194304]),(16384,[4194304,4194432,4194560]),(16385,[4194560,4194816]),(16386,[4194816,4195072]),(17712,[4534272,4534528]),(17746,[4542976,4543232]),(17747,[4543232,4543488]),(17748,[4543488,4543744]),(17749,[4543744,4544000]),(19483,[4987648,4987904]),(19484,[4987904,4988160]),(20025,[5126400,5126656]),(20026,[5126656,5126912]),(20161,[5161216,5161472]),(20162,[5161472,5161728]),(20163,[5161728,5161984]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20166,[5162496,5162752]),(20167,[5162752,5163008]),(20168,[5163008,5163264]),(20338,[5206528,5206784]),(20339,[5206784,5207040]),(20471,[5240576,5240832]),(20472,[5240832,5241088])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z14: z12.all (z7q 195 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z13: (List.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0 z12) = 493150772256:= by decide +kernel
def z15:List (Nat×List Nat):= [(20473,[5241088,5241344]),(20474,[5241344,5241600]),(20475,[5241600,5241856]),(20476,[5241856,5242112]),(20477,[5242112,5242368]),(20478,[5242368,5242624]),(20479,[5242624,5242880]),(20480,[5242880,5243136]),(20481,[5243136,5243392]),(21062,[5391872,5392128]),(21063,[5392128,5392384]),(21064,[5392384,5392640]),(21254,[5441024,5441280]),(21255,[5441280,5441536]),(21295,[5451520,5451776]),(21296,[5451776,5452032]),(21297,[5452032,5452288]),(21298,[5452288,5452544]),(21299,[5452544,5452800]),(21833,[5589248,5589504]),(21834,[5589504,5589760]),(21835,[5589760,5590016]),(21836,[5590016,5590272]),(21837,[5590272,5590528]),(21838,[5590528,5590784])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17: z15.all (z7q 195 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z16: (List.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0 z15) = 4996804096:= by decide +kernel
def z18:List (Nat×List Nat):= [(21839,[5590784,5591040]),(21840,[5591040,5591296]),(21841,[5591296,5591552]),(21842,[5591552,5591808]),(21843,[5591808,5592064]),(23663,[6057728,6057984]),(23664,[6057984,6058240]),(28339,[7254784,7255040]),(28340,[7255040,7255296]),(29124,[7455744,7456000]),(29125,[7456000,7456256]),(29126,[7456256,7456512]),(29127,[7456512,7456768]),(29128,[7456768,7457024]),(29377,[7520512,7520768]),(29378,[7520768,7521024]),(29486,[7548416,7548672]),(29487,[7548672,7548928]),(29488,[7548928,7549184]),(29489,[7549184,7549440]),(29490,[7549440,7549696])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a: z18.all (z7q 195 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19: (List.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0 z18) = 223975424:= by decide +kernel
def data:= zh ++ zk ++ zn ++ zq ++ zt ++ zw ++ zz ++ z12 ++ z15 ++ z18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2822129956437+13107*D)≤534*D*R:= by decide +kernel
end Zc
namespace Zd
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[188,205,222,239,256]),(1,[256,288,320,352,384,448,512]),(2,[512,768]),(3,[768,1024]),(4,[1024,1280]),(5,[1280,1536]),(6,[1536,1792]),(7,[1792,2048]),(8,[2048,2304]),(9,[2304,2560]),(10,[2560,2816]),(11,[2816,3072]),(12,[3072,3328]),(13,[3328,3584]),(14,[3584,3840]),(15,[3840,4096]),(1770,[453120,453376]),(1771,[453376,453632]),(1818,[465408,465664]),(1819,[465664,465920]),(2259,[578304,578560]),(2260,[578560,578816]),(2338,[598528,598784]),(2339,[598784,599040]),(2340,[599040,599296])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 188 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0 zh) = 884628413086:= by decide +kernel
def zk:List (Nat×List Nat):= [(3118,[798208,798464]),(3119,[798464,798720]),(3120,[798720,798976]),(3121,[798976,799232]),(3122,[799232,799488]),(3272,[837632,837888]),(3273,[837888,838144]),(3274,[838144,838400]),(3275,[838400,838656]),(3276,[838656,838912]),(4915,[1258240,1258496]),(4916,[1258496,1258752]),(4917,[1258752,1259008]),(4918,[1259008,1259264]),(5037,[1289472,1289728]),(5038,[1289728,1289984]),(5039,[1289984,1290240]),(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5042,[1290752,1291008]),(5043,[1291008,1291264]),(5044,[1291264,1291520]),(5313,[1360128,1360384]),(5314,[1360384,1360640]),(5452,[1395712,1395968])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 188 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0 zk) = 294155008:= by decide +kernel
def zn:List (Nat×List Nat):= [(5453,[1395968,1396224]),(5454,[1396224,1396480]),(5455,[1396480,1396736]),(5456,[1396736,1396992]),(5457,[1396992,1397248]),(5458,[1397248,1397504]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(5462,[1398272,1398528]),(5849,[1497344,1497600]),(5850,[1497600,1497856]),(7022,[1797632,1797888]),(7023,[1797888,1798144]),(7024,[1798144,1798400]),(7084,[1813504,1813760]),(7085,[1813760,1814016]),(7279,[1863424,1863680]),(7280,[1863680,1863936]),(7281,[1863936,1864192]),(7282,[1864192,1864448]),(8185,[2095360,2095616]),(8186,[2095616,2095872]),(8187,[2095872,2096128]),(8188,[2096128,2096384])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zp: zn.all (z7q 188 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zo: (List.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0 zn) = 476634880:= by decide +kernel
def zq:List (Nat×List Nat):= [(8189,[2096384,2096640]),(8190,[2096640,2096896]),(8191,[2096896,2097152]),(9038,[2313728,2313984]),(9039,[2313984,2314240]),(9040,[2314240,2314496]),(11298,[2892288,2892544]),(11299,[2892544,2892800]),(12286,[3145216,3145472]),(12287,[3145472,3145728]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(12290,[3146240,3146496]),(12291,[3146496,3146752]),(12292,[3146752,3147008]),(12293,[3147008,3147264]),(12294,[3147264,3147520]),(12295,[3147520,3147776]),(12296,[3147776,3148032]),(12398,[3173888,3174144]),(12399,[3174144,3174400]),(12480,[3194880,3195136]),(12481,[3195136,3195392]),(12482,[3195392,3195648]),(12483,[3195648,3195904])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zs: zq.all (z7q 188 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zr: (List.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0 zq) = 2558444288:= by decide +kernel
def zt:List (Nat×List Nat):= [(12484,[3195904,3196160]),(12874,[3295744,3296000]),(12875,[3296000,3296256]),(13100,[3353600,3353856]),(13101,[3353856,3354112]),(13102,[3354112,3354368]),(13103,[3354368,3354624]),(13104,[3354624,3354880]),(13105,[3354880,3355136]),(13106,[3355136,3355264,3355328,3355392]),(13107,[3355392,3355456,3355520,3355648]),(13108,[3355648,3355776,3355904]),(13109,[3355904,3356160]),(13110,[3356160,3356416]),(13111,[3356416,3356672]),(13112,[3356672,3356928]),(13113,[3356928,3357184]),(13114,[3357184,3357440]),(13558,[3470848,3471104]),(13559,[3471104,3471360]),(13647,[3493632,3493888]),(13648,[3493888,3494144]),(13649,[3494144,3494400]),(13650,[3494400,3494656]),(13651,[3494656,3494912])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zv: zt.all (z7q 188 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zu: (List.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0 zt) = 143575068800:= by decide +kernel
def zw:List (Nat×List Nat):= [(13652,[3494912,3495168]),(13653,[3495168,3495424]),(14562,[3727872,3728128]),(14563,[3728128,3728384]),(14564,[3728384,3728640]),(14565,[3728640,3728896]),(14566,[3728896,3729152]),(15018,[3844608,3844864]),(15019,[3844864,3845120]),(15020,[3845120,3845376]),(15021,[3845376,3845632]),(15120,[3870720,3870976]),(15121,[3870976,3871232]),(15122,[3871232,3871488]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(15125,[3872000,3872256]),(15126,[3872256,3872512]),(15127,[3872512,3872768]),(15211,[3894016,3894272]),(15212,[3894272,3894528]),(15602,[3994112,3994368]),(15603,[3994368,3994624]),(15604,[3994624,3994880]),(15605,[3994880,3995136])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zy: zw.all (z7q 188 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zx: (List.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0 zw) = 913098752:= by decide +kernel
def zz:List (Nat×List Nat):= [(15818,[4049408,4049664]),(15819,[4049664,4049920]),(15940,[4080640,4080896]),(15941,[4080896,4081152]),(16362,[4188672,4188928]),(16363,[4188928,4189184]),(16364,[4189184,4189440]),(16365,[4189440,4189696]),(16366,[4189696,4189952]),(16367,[4189952,4190208]),(16368,[4190208,4190464]),(16369,[4190464,4190720]),(16370,[4190720,4190976]),(16371,[4190976,4191232]),(16372,[4191232,4191488]),(16373,[4191488,4191744]),(16374,[4191744,4192000]),(16375,[4192000,4192256]),(16376,[4192256,4192512]),(16377,[4192512,4192768]),(16378,[4192768,4193024]),(16379,[4193024,4193152,4193280]),(16380,[4193280,4193408,4193472,4193536]),(16381,[4193536,4193600,4193664,4193696,4193728,4193760,4193792]),(16382,[4193792,4193824,4193856,4193888,4193920,4193952,4193984,4194016,4194048])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11: zz.all (z7q 188 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10: (List.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0 zz) = 1268400894368:= by decide +kernel
def z12:List (Nat×List Nat):= [(16383,[4194048,4194080,4194112,4194144,4194176,4194208,4194240,4194304]),(16384,[4194304,4194560]),(16385,[4194560,4194816]),(16386,[4194816,4195072]),(17712,[4534272,4534528]),(17746,[4542976,4543232]),(17747,[4543232,4543488]),(17748,[4543488,4543744]),(17749,[4543744,4544000]),(19483,[4987648,4987904]),(19484,[4987904,4988160]),(20025,[5126400,5126656]),(20026,[5126656,5126912]),(20161,[5161216,5161472]),(20162,[5161472,5161728]),(20163,[5161728,5161984]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20166,[5162496,5162752]),(20167,[5162752,5163008]),(20168,[5163008,5163264]),(20338,[5206528,5206784]),(20339,[5206784,5207040]),(20471,[5240576,5240832]),(20472,[5240832,5241088])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z14: z12.all (z7q 188 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z13: (List.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0 z12) = 511248361792:= by decide +kernel
def z15:List (Nat×List Nat):= [(20473,[5241088,5241344]),(20474,[5241344,5241600]),(20475,[5241600,5241856]),(20476,[5241856,5242112]),(20477,[5242112,5242368]),(20478,[5242368,5242624]),(20479,[5242624,5242880]),(20480,[5242880,5243136]),(20481,[5243136,5243392]),(21062,[5391872,5392128]),(21063,[5392128,5392384]),(21064,[5392384,5392640]),(21254,[5441024,5441280]),(21255,[5441280,5441536]),(21295,[5451520,5451776]),(21296,[5451776,5452032]),(21297,[5452032,5452288]),(21298,[5452288,5452544]),(21299,[5452544,5452800]),(21833,[5589248,5589504]),(21834,[5589504,5589760]),(21835,[5589760,5590016]),(21836,[5590016,5590272]),(21837,[5590272,5590528]),(21838,[5590528,5590784])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17: z15.all (z7q 188 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z16: (List.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0 z15) = 4319489280:= by decide +kernel
def z18:List (Nat×List Nat):= [(21839,[5590784,5591040]),(21840,[5591040,5591296]),(21841,[5591296,5591552]),(21842,[5591552,5591808]),(21843,[5591808,5592064]),(23663,[6057728,6057984]),(23664,[6057984,6058240]),(28339,[7254784,7255040]),(28340,[7255040,7255296]),(29124,[7455744,7456000]),(29125,[7456000,7456256]),(29126,[7456256,7456512]),(29127,[7456512,7456768]),(29128,[7456768,7457024]),(29377,[7520512,7520768]),(29378,[7520768,7521024]),(29486,[7548416,7548672]),(29487,[7548672,7548928]),(29488,[7548928,7549184]),(29489,[7549184,7549440]),(29490,[7549440,7549696])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a: z18.all (z7q 188 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19: (List.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0 z18) = 182737920:= by decide +kernel
def data:= zh ++ zk ++ zn ++ zq ++ zt ++ zw ++ zz ++ z12 ++ z15 ++ z18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2816597298174+13107*D)≤534*D*R:= by decide +kernel
end Zd
namespace Ze
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[174,194,215,235,256]),(1,[256,288,320,352,384,448,512]),(2,[512,768]),(3,[768,1024]),(4,[1024,1280]),(5,[1280,1536]),(6,[1536,1792]),(7,[1792,2048]),(8,[2048,2304]),(9,[2304,2560]),(10,[2560,2816]),(11,[2816,3072]),(12,[3072,3328]),(13,[3328,3584]),(14,[3584,3840]),(15,[3840,4096]),(1770,[453120,453376]),(1771,[453376,453632]),(1818,[465408,465664]),(1819,[465664,465920]),(2259,[578304,578560]),(2260,[578560,578816]),(2338,[598528,598784]),(2339,[598784,599040]),(2340,[599040,599296])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 174 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0 zh) = 1052699920844:= by decide +kernel
def zk:List (Nat×List Nat):= [(3118,[798208,798464]),(3119,[798464,798720]),(3120,[798720,798976]),(3121,[798976,799232]),(3122,[799232,799488]),(3272,[837632,837888]),(3273,[837888,838144]),(3274,[838144,838400]),(3275,[838400,838656]),(3276,[838656,838912]),(4915,[1258240,1258496]),(4916,[1258496,1258752]),(4917,[1258752,1259008]),(4918,[1259008,1259264]),(5037,[1289472,1289728]),(5038,[1289728,1289984]),(5039,[1289984,1290240]),(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5042,[1290752,1291008]),(5043,[1291008,1291264]),(5044,[1291264,1291520]),(5313,[1360128,1360384]),(5314,[1360384,1360640]),(5452,[1395712,1395968])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 174 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0 zk) = 267854592:= by decide +kernel
def zn:List (Nat×List Nat):= [(5453,[1395968,1396224]),(5454,[1396224,1396480]),(5455,[1396480,1396736]),(5456,[1396736,1396992]),(5457,[1396992,1397248]),(5458,[1397248,1397504]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(5462,[1398272,1398528]),(5849,[1497344,1497600]),(5850,[1497600,1497856]),(7022,[1797632,1797888]),(7023,[1797888,1798144]),(7024,[1798144,1798400]),(7084,[1813504,1813760]),(7085,[1813760,1814016]),(7279,[1863424,1863680]),(7280,[1863680,1863936]),(7281,[1863936,1864192]),(7282,[1864192,1864448]),(8185,[2095360,2095616]),(8186,[2095616,2095872]),(8187,[2095872,2096128]),(8188,[2096128,2096384])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zp: zn.all (z7q 174 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zo: (List.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0 zn) = 430046208:= by decide +kernel
def zq:List (Nat×List Nat):= [(8189,[2096384,2096640]),(8190,[2096640,2096896]),(8191,[2096896,2097152]),(9038,[2313728,2313984]),(9039,[2313984,2314240]),(9040,[2314240,2314496]),(11298,[2892288,2892544]),(11299,[2892544,2892800]),(12286,[3145216,3145472]),(12287,[3145472,3145728]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(12290,[3146240,3146496]),(12291,[3146496,3146752]),(12292,[3146752,3147008]),(12293,[3147008,3147264]),(12294,[3147264,3147520]),(12295,[3147520,3147776]),(12296,[3147776,3148032]),(12398,[3173888,3174144]),(12399,[3174144,3174400]),(12480,[3194880,3195136]),(12481,[3195136,3195392]),(12482,[3195392,3195648]),(12483,[3195648,3195904])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zs: zq.all (z7q 174 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zr: (List.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0 zq) = 2368816384:= by decide +kernel
def zt:List (Nat×List Nat):= [(12484,[3195904,3196160]),(12874,[3295744,3296000]),(12875,[3296000,3296256]),(13100,[3353600,3353856]),(13101,[3353856,3354112]),(13102,[3354112,3354368]),(13103,[3354368,3354624]),(13104,[3354624,3354880]),(13105,[3354880,3355136]),(13106,[3355136,3355264,3355328,3355392]),(13107,[3355392,3355456,3355520,3355584,3355648]),(13108,[3355648,3355776,3355904]),(13109,[3355904,3356160]),(13110,[3356160,3356416]),(13111,[3356416,3356672]),(13112,[3356672,3356928]),(13113,[3356928,3357184]),(13114,[3357184,3357440]),(13558,[3470848,3471104]),(13559,[3471104,3471360]),(13647,[3493632,3493888]),(13648,[3493888,3494144]),(13649,[3494144,3494400]),(13650,[3494400,3494656]),(13651,[3494656,3494912])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zv: zt.all (z7q 174 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zu: (List.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0 zt) = 109958352576:= by decide +kernel
def zw:List (Nat×List Nat):= [(13652,[3494912,3495168]),(13653,[3495168,3495424]),(14562,[3727872,3728128]),(14563,[3728128,3728384]),(14564,[3728384,3728640]),(14565,[3728640,3728896]),(14566,[3728896,3729152]),(15018,[3844608,3844864]),(15019,[3844864,3845120]),(15020,[3845120,3845376]),(15021,[3845376,3845632]),(15120,[3870720,3870976]),(15121,[3870976,3871232]),(15122,[3871232,3871488]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(15125,[3872000,3872256]),(15126,[3872256,3872512]),(15127,[3872512,3872768]),(15211,[3894016,3894272]),(15212,[3894272,3894528]),(15602,[3994112,3994368]),(15603,[3994368,3994624]),(15604,[3994624,3994880]),(15605,[3994880,3995136])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zy: zw.all (z7q 174 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zx: (List.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0 zw) = 830308096:= by decide +kernel
def zz:List (Nat×List Nat):= [(15818,[4049408,4049664]),(15819,[4049664,4049920]),(15940,[4080640,4080896]),(15941,[4080896,4081152]),(16362,[4188672,4188928]),(16363,[4188928,4189184]),(16364,[4189184,4189440]),(16365,[4189440,4189696]),(16366,[4189696,4189952]),(16367,[4189952,4190208]),(16368,[4190208,4190464]),(16369,[4190464,4190720]),(16370,[4190720,4190976]),(16371,[4190976,4191232]),(16372,[4191232,4191488]),(16373,[4191488,4191744]),(16374,[4191744,4192000]),(16375,[4192000,4192256]),(16376,[4192256,4192512]),(16377,[4192512,4192768]),(16378,[4192768,4193024]),(16379,[4193024,4193280]),(16380,[4193280,4193408,4193536]),(16381,[4193536,4193600,4193664,4193696,4193728,4193760,4193792]),(16382,[4193792,4193824,4193856,4193888,4193920,4193952,4193968,4193984,4194000,4194016,4194032,4194048])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11: zz.all (z7q 174 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10: (List.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0 zz) = 1132749905728:= by decide +kernel
def z12:List (Nat×List Nat):= [(16383,[4194048,4194080,4194112,4194144,4194176,4194208,4194240,4194304]),(16384,[4194304,4194560]),(16385,[4194560,4194816]),(16386,[4194816,4195072]),(17712,[4534272,4534528]),(17746,[4542976,4543232]),(17747,[4543232,4543488]),(17748,[4543488,4543744]),(17749,[4543744,4544000]),(19483,[4987648,4987904]),(19484,[4987904,4988160]),(20025,[5126400,5126656]),(20026,[5126656,5126912]),(20161,[5161216,5161472]),(20162,[5161472,5161728]),(20163,[5161728,5161984]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20166,[5162496,5162752]),(20167,[5162752,5163008]),(20168,[5163008,5163264]),(20338,[5206528,5206784]),(20339,[5206784,5207040]),(20471,[5240576,5240832]),(20472,[5240832,5241088])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z14: z12.all (z7q 174 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z13: (List.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0 z12) = 512672875360:= by decide +kernel
def z15:List (Nat×List Nat):= [(20473,[5241088,5241344]),(20474,[5241344,5241600]),(20475,[5241600,5241856]),(20476,[5241856,5242112]),(20477,[5242112,5242368]),(20478,[5242368,5242624]),(20479,[5242624,5242880]),(20480,[5242880,5243136]),(20481,[5243136,5243392]),(21062,[5391872,5392128]),(21063,[5392128,5392384]),(21064,[5392384,5392640]),(21254,[5441024,5441280]),(21255,[5441280,5441536]),(21295,[5451520,5451776]),(21296,[5451776,5452032]),(21297,[5452032,5452288]),(21298,[5452288,5452544]),(21299,[5452544,5452800]),(21833,[5589248,5589504]),(21834,[5589504,5589760]),(21835,[5589760,5590016]),(21836,[5590016,5590272]),(21837,[5590272,5590528]),(21838,[5590528,5590784])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17: z15.all (z7q 174 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z16: (List.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0 z15) = 3975932416:= by decide +kernel
def z18:List (Nat×List Nat):= [(21839,[5590784,5591040]),(21840,[5591040,5591296]),(21841,[5591296,5591552]),(21842,[5591552,5591808]),(21843,[5591808,5592064]),(23663,[6057728,6057984]),(23664,[6057984,6058240]),(28339,[7254784,7255040]),(28340,[7255040,7255296]),(29124,[7455744,7456000]),(29125,[7456000,7456256]),(29126,[7456256,7456512]),(29127,[7456512,7456768]),(29128,[7456768,7457024]),(29377,[7520512,7520768]),(29378,[7520768,7521024]),(29486,[7548416,7548672]),(29487,[7548672,7548928]),(29488,[7548928,7549184]),(29489,[7549184,7549440]),(29490,[7549440,7549696])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a: z18.all (z7q 174 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19: (List.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0 z18) = 159480064:= by decide +kernel
def data:= zh ++ zk ++ zn ++ zq ++ zt ++ zw ++ zz ++ z12 ++ z15 ++ z18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2816113492268+13107*D)≤534*D*R:= by decide +kernel
end Ze
namespace Zf
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[162,185,209,232,256]),(1,[256,320,384,512]),(2,[512,768]),(3,[768,1024]),(4,[1024,1280]),(5,[1280,1536]),(6,[1536,1792]),(7,[1792,2048]),(8,[2048,2304]),(9,[2304,2560]),(10,[2560,2816]),(11,[2816,3072]),(12,[3072,3328]),(13,[3328,3584]),(14,[3584,3840]),(15,[3840,4096]),(1770,[453120,453376]),(1771,[453376,453632]),(1818,[465408,465664]),(1819,[465664,465920]),(2259,[578304,578560]),(2260,[578560,578816]),(2338,[598528,598784]),(2339,[598784,599040]),(2340,[599040,599296])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 162 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0 zh) = 1134622723264:= by decide +kernel
def zk:List (Nat×List Nat):= [(3118,[798208,798464]),(3119,[798464,798720]),(3120,[798720,798976]),(3121,[798976,799232]),(3122,[799232,799488]),(3272,[837632,837888]),(3273,[837888,838144]),(3274,[838144,838400]),(3275,[838400,838656]),(3276,[838656,838912]),(4915,[1258240,1258496]),(4916,[1258496,1258752]),(4917,[1258752,1259008]),(4918,[1259008,1259264]),(5037,[1289472,1289728]),(5038,[1289728,1289984]),(5039,[1289984,1290240]),(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5042,[1290752,1291008]),(5043,[1291008,1291264]),(5044,[1291264,1291520]),(5313,[1360128,1360384]),(5314,[1360384,1360640]),(5452,[1395712,1395968])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 162 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0 zk) = 195735808:= by decide +kernel
def zn:List (Nat×List Nat):= [(5453,[1395968,1396224]),(5454,[1396224,1396480]),(5455,[1396480,1396736]),(5456,[1396736,1396992]),(5457,[1396992,1397248]),(5458,[1397248,1397504]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(5462,[1398272,1398528]),(5849,[1497344,1497600]),(5850,[1497600,1497856]),(7022,[1797632,1797888]),(7023,[1797888,1798144]),(7024,[1798144,1798400]),(7084,[1813504,1813760]),(7085,[1813760,1814016]),(7279,[1863424,1863680]),(7280,[1863680,1863936]),(7281,[1863936,1864192]),(7282,[1864192,1864448]),(8185,[2095360,2095616]),(8186,[2095616,2095872]),(8187,[2095872,2096128]),(8188,[2096128,2096384])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zp: zn.all (z7q 162 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zo: (List.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0 zn) = 310017280:= by decide +kernel
def zq:List (Nat×List Nat):= [(8189,[2096384,2096640]),(8190,[2096640,2096896]),(8191,[2096896,2097152]),(9038,[2313728,2313984]),(9039,[2313984,2314240]),(9040,[2314240,2314496]),(11298,[2892288,2892544]),(11299,[2892544,2892800]),(12286,[3145216,3145472]),(12287,[3145472,3145728]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(12290,[3146240,3146496]),(12291,[3146496,3146752]),(12292,[3146752,3147008]),(12293,[3147008,3147264]),(12294,[3147264,3147520]),(12295,[3147520,3147776]),(12296,[3147776,3148032]),(12398,[3173888,3174144]),(12399,[3174144,3174400]),(12480,[3194880,3195136]),(12481,[3195136,3195392]),(12482,[3195392,3195648]),(12483,[3195648,3195904])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zs: zq.all (z7q 162 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zr: (List.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0 zq) = 1777036800:= by decide +kernel
def zt:List (Nat×List Nat):= [(12484,[3195904,3196160]),(12874,[3295744,3296000]),(12875,[3296000,3296256]),(13100,[3353600,3353856]),(13101,[3353856,3354112]),(13102,[3354112,3354368]),(13103,[3354368,3354624]),(13104,[3354624,3354880]),(13105,[3354880,3355136]),(13106,[3355136,3355264,3355392]),(13107,[3355392,3355520,3355648]),(13108,[3355648,3355904]),(13109,[3355904,3356160]),(13110,[3356160,3356416]),(13111,[3356416,3356672]),(13112,[3356672,3356928]),(13113,[3356928,3357184]),(13114,[3357184,3357440]),(13558,[3470848,3471104]),(13559,[3471104,3471360]),(13647,[3493632,3493888]),(13648,[3493888,3494144]),(13649,[3494144,3494400]),(13650,[3494400,3494656]),(13651,[3494656,3494912])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zv: zt.all (z7q 162 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zu: (List.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0 zt) = 173804350080:= by decide +kernel
def zw:List (Nat×List Nat):= [(13652,[3494912,3495168]),(13653,[3495168,3495424]),(14562,[3727872,3728128]),(14563,[3728128,3728384]),(14564,[3728384,3728640]),(14565,[3728640,3728896]),(14566,[3728896,3729152]),(15018,[3844608,3844864]),(15019,[3844864,3845120]),(15020,[3845120,3845376]),(15021,[3845376,3845632]),(15120,[3870720,3870976]),(15121,[3870976,3871232]),(15122,[3871232,3871488]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(15125,[3872000,3872256]),(15126,[3872256,3872512]),(15127,[3872512,3872768]),(15211,[3894016,3894272]),(15212,[3894272,3894528]),(15602,[3994112,3994368]),(15603,[3994368,3994624]),(15604,[3994624,3994880]),(15605,[3994880,3995136])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zy: zw.all (z7q 162 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zx: (List.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0 zw) = 605406976:= by decide +kernel
def zz:List (Nat×List Nat):= [(15818,[4049408,4049664]),(15819,[4049664,4049920]),(15940,[4080640,4080896]),(15941,[4080896,4081152]),(16362,[4188672,4188928]),(16363,[4188928,4189184]),(16364,[4189184,4189440]),(16365,[4189440,4189696]),(16366,[4189696,4189952]),(16367,[4189952,4190208]),(16368,[4190208,4190464]),(16369,[4190464,4190720]),(16370,[4190720,4190976]),(16371,[4190976,4191232]),(16372,[4191232,4191488]),(16373,[4191488,4191744]),(16374,[4191744,4192000]),(16375,[4192000,4192256]),(16376,[4192256,4192512]),(16377,[4192512,4192768]),(16378,[4192768,4193024]),(16379,[4193024,4193280]),(16380,[4193280,4193408,4193536]),(16381,[4193536,4193664,4193728,4193792]),(16382,[4193792,4193856,4193888,4193920,4193952,4193984,4194016,4194048])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z11: zz.all (z7q 162 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10: (List.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0 zz) = 981305214272:= by decide +kernel
def z12:List (Nat×List Nat):= [(16383,[4194048,4194080,4194112,4194176,4194240,4194304]),(16384,[4194304,4194560]),(16385,[4194560,4194816]),(16386,[4194816,4195072]),(17712,[4534272,4534528]),(17746,[4542976,4543232]),(17747,[4543232,4543488]),(17748,[4543488,4543744]),(17749,[4543744,4544000]),(19483,[4987648,4987904]),(19484,[4987904,4988160]),(20025,[5126400,5126656]),(20026,[5126656,5126912]),(20161,[5161216,5161472]),(20162,[5161472,5161728]),(20163,[5161728,5161984]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20166,[5162496,5162752]),(20167,[5162752,5163008]),(20168,[5163008,5163264]),(20338,[5206528,5206784]),(20339,[5206784,5207040]),(20471,[5240576,5240832]),(20472,[5240832,5241088])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z14: z12.all (z7q 162 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z13: (List.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0 z12) = 527858033792:= by decide +kernel
def z15:List (Nat×List Nat):= [(20473,[5241088,5241344]),(20474,[5241344,5241600]),(20475,[5241600,5241856]),(20476,[5241856,5242112]),(20477,[5242112,5242368]),(20478,[5242368,5242624]),(20479,[5242624,5242880]),(20480,[5242880,5243136]),(20481,[5243136,5243392]),(21062,[5391872,5392128]),(21063,[5392128,5392384]),(21064,[5392384,5392640]),(21254,[5441024,5441280]),(21255,[5441280,5441536]),(21295,[5451520,5451776]),(21296,[5451776,5452032]),(21297,[5452032,5452288]),(21298,[5452288,5452544]),(21299,[5452544,5452800]),(21833,[5589248,5589504]),(21834,[5589504,5589760]),(21835,[5589760,5590016]),(21836,[5590016,5590272]),(21837,[5590272,5590528]),(21838,[5590528,5590784])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z17: z15.all (z7q 162 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z16: (List.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0 z15) = 2991391488:= by decide +kernel
def z18:List (Nat×List Nat):= [(21839,[5590784,5591040]),(21840,[5591040,5591296]),(21841,[5591296,5591552]),(21842,[5591552,5591808]),(21843,[5591808,5592064]),(23663,[6057728,6057984]),(23664,[6057984,6058240]),(28339,[7254784,7255040]),(28340,[7255040,7255296]),(29124,[7455744,7456000]),(29125,[7456000,7456256]),(29126,[7456256,7456512]),(29127,[7456512,7456768]),(29128,[7456768,7457024]),(29377,[7520512,7520768]),(29378,[7520768,7521024]),(29486,[7548416,7548672]),(29487,[7548672,7548928]),(29488,[7548928,7549184]),(29489,[7549184,7549440]),(29490,[7549440,7549696])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1a: z18.all (z7q 162 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z19: (List.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0 z18) = 107128320:= by decide +kernel
def data:= zh ++ zk ++ zn ++ zq ++ zt ++ zw ++ zz ++ z12 ++ z15 ++ z18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2823577038080+13107*D)≤534*D*R:= by decide +kernel
end Zf
namespace Zg
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[132,139,147,155,163,170,178,186,194,209,225,240,256]),(1,[256,272,288,320,352,384,448,512]),(2,[512,768]),(3,[768,1024]),(4,[1024,1280]),(5,[1280,1536]),(6,[1536,1792]),(7,[1792,2048]),(8,[2048,2304]),(9,[2304,2560]),(10,[2560,2816]),(11,[2816,3072]),(1771,[453376,453632]),(3119,[798464,798720]),(3120,[798720,798976]),(3121,[798976,799232]),(3273,[837888,838144]),(3274,[838144,838400]),(3275,[838400,838656]),(3276,[838656,838912]),(4915,[1258240,1258496]),(4916,[1258496,1258752]),(4917,[1258752,1259008]),(5038,[1289728,1289984]),(5039,[1289984,1290240])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 132 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w70 70 3656336010 p.2) 0 zh) = 1611304709098:= by decide +kernel
def zk:List (Nat×List Nat):= [(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5042,[1290752,1291008]),(5043,[1291008,1291264]),(5313,[1360128,1360384]),(5454,[1396224,1396480]),(5455,[1396480,1396736]),(5456,[1396736,1396992]),(5457,[1396992,1397248]),(5458,[1397248,1397504]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(7280,[1863680,1863936]),(7281,[1863936,1864192]),(8187,[2095872,2096128]),(8188,[2096128,2096384]),(8189,[2096384,2096640]),(8190,[2096640,2096896]),(9039,[2313984,2314240]),(11299,[2892544,2892800]),(12287,[3145472,3145728]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(12290,[3146240,3146496])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 132 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w70 70 3656336010 p.2) 0 zk) = 2162942208:= by decide +kernel
def zn:List (Nat×List Nat):= [(12291,[3146496,3146752]),(12292,[3146752,3147008]),(12293,[3147008,3147264]),(12294,[3147264,3147520]),(12398,[3173888,3174144]),(12481,[3195136,3195392]),(12482,[3195392,3195648]),(12483,[3195648,3195904]),(13102,[3354112,3354368]),(13103,[3354368,3354624]),(13104,[3354624,3354880]),(13105,[3354880,3355136]),(13106,[3355136,3355264,3355328,3355392]),(13107,[3355392,3355456,3355520,3355584,3355648]),(13108,[3355648,3355776,3355904]),(13109,[3355904,3356160]),(13110,[3356160,3356416]),(13111,[3356416,3356672]),(13112,[3356672,3356928]),(13649,[3494144,3494400]),(13650,[3494400,3494656]),(13651,[3494656,3494912]),(13652,[3494912,3495168]),(13653,[3495168,3495424]),(14563,[3728128,3728384])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zp: zn.all (z7q 132 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zo: (List.foldl (fun n p=>n+zg z76 z8a w70 70 3656336010 p.2) 0 zn) = 72832145216:= by decide +kernel
def zq:List (Nat×List Nat):= [(14564,[3728384,3728640]),(14565,[3728640,3728896]),(15019,[3844864,3845120]),(15020,[3845120,3845376]),(15121,[3870976,3871232]),(15122,[3871232,3871488]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(15125,[3872000,3872256]),(15126,[3872256,3872512]),(15602,[3994112,3994368]),(15603,[3994368,3994624]),(15604,[3994624,3994880]),(15605,[3994880,3995136]),(15941,[4080896,4081152]),(16368,[4190208,4190464]),(16369,[4190464,4190720]),(16370,[4190720,4190976]),(16371,[4190976,4191232]),(16372,[4191232,4191488]),(16373,[4191488,4191744]),(16374,[4191744,4192000]),(16375,[4192000,4192256]),(16376,[4192256,4192512]),(16377,[4192512,4192768])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zs: zq.all (z7q 132 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zr: (List.foldl (fun n p=>n+zg z76 z8a w70 70 3656336010 p.2) 0 zq) = 1003542784:= by decide +kernel
def zt:List (Nat×List Nat):= [(16378,[4192768,4193024]),(16379,[4193024,4193280]),(16380,[4193280,4193408,4193536]),(16381,[4193536,4193600,4193664,4193728,4193760,4193792]),(16382,[4193792,4193824,4193856,4193888,4193904,4193920,4193936,4193952,4193968,4193984,4194000,4194016,4194032,4194048]),(16383,[4194048,4194064,4194080,4194096,4194112,4194128,4194144,4194160,4194176,4194208,4194240,4194304]),(16384,[4194304,4194560]),(16385,[4194560,4194816]),(17712,[4534272,4534528]),(17747,[4543232,4543488]),(17748,[4543488,4543744]),(20162,[5161472,5161728]),(20163,[5161728,5161984]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20166,[5162496,5162752]),(20167,[5162752,5163008]),(20473,[5241088,5241344]),(20474,[5241344,5241600]),(20475,[5241600,5241856]),(20476,[5241856,5242112]),(20477,[5242112,5242368]),(20478,[5242368,5242624]),(20479,[5242624,5242880]),(20480,[5242880,5243136])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zv: zt.all (z7q 132 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zu: (List.foldl (fun n p=>n+zg z76 z8a w70 70 3656336010 p.2) 0 zt) = 1127274028016:= by decide +kernel
def zw:List (Nat×List Nat):= [(21296,[5451776,5452032]),(21297,[5452032,5452288]),(21298,[5452288,5452544]),(21837,[5590272,5590528]),(21838,[5590528,5590784]),(21839,[5590784,5591040]),(21840,[5591040,5591296]),(21841,[5591296,5591552]),(21842,[5591552,5591808]),(21843,[5591808,5592064]),(23664,[6057984,6058240]),(29125,[7456000,7456256]),(29126,[7456256,7456512]),(29378,[7520768,7521024]),(29488,[7548928,7549184]),(29489,[7549184,7549440]),(29490,[7549440,7549696])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zy: zw.all (z7q 132 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zx: (List.foldl (fun n p=>n+zg z76 z8a w70 70 3656336010 p.2) 0 zw) = 97195264:= by decide +kernel
def data:= zh ++ zk ++ zn ++ zq ++ zt ++ zw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2814674562586+13107*D)≤534*D*R:= by decide +kernel
end Zg
namespace Zh
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[100,109,114,119,129,139,148,158,168,178,187,197,217,236,256]),(1,[256,288,320,384,512]),(2,[512,768]),(3,[768,1024]),(4,[1024,1280]),(5,[1280,1536]),(6,[1536,1792]),(7,[1792,2048]),(8,[2048,2304]),(9,[2304,2560]),(10,[2560,2816]),(11,[2816,3072]),(1771,[453376,453632]),(3119,[798464,798720]),(3120,[798720,798976]),(3121,[798976,799232]),(3273,[837888,838144]),(3274,[838144,838400]),(3275,[838400,838656]),(3276,[838656,838912]),(4915,[1258240,1258496]),(4916,[1258496,1258752]),(4917,[1258752,1259008]),(5038,[1289728,1289984]),(5039,[1289984,1290240])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 100 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w76 76 6050210285 p.2) 0 zh) = 2123254076803:= by decide +kernel
def zk:List (Nat×List Nat):= [(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5042,[1290752,1291008]),(5043,[1291008,1291264]),(5313,[1360128,1360384]),(5454,[1396224,1396480]),(5455,[1396480,1396736]),(5456,[1396736,1396992]),(5457,[1396992,1397248]),(5458,[1397248,1397504]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(7280,[1863680,1863936]),(7281,[1863936,1864192]),(8187,[2095872,2096128]),(8188,[2096128,2096384]),(8189,[2096384,2096640]),(8190,[2096640,2096896]),(9039,[2313984,2314240]),(11299,[2892544,2892800]),(12287,[3145472,3145728]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(12290,[3146240,3146496])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 100 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w76 76 6050210285 p.2) 0 zk) = 1200842752:= by decide +kernel
def zn:List (Nat×List Nat):= [(12291,[3146496,3146752]),(12292,[3146752,3147008]),(12293,[3147008,3147264]),(12294,[3147264,3147520]),(12398,[3173888,3174144]),(12481,[3195136,3195392]),(12482,[3195392,3195648]),(12483,[3195648,3195904]),(13102,[3354112,3354368]),(13103,[3354368,3354624]),(13104,[3354624,3354880]),(13105,[3354880,3355136]),(13106,[3355136,3355264,3355328,3355392]),(13107,[3355392,3355456,3355520,3355648]),(13108,[3355648,3355904]),(13109,[3355904,3356160]),(13110,[3356160,3356416]),(13111,[3356416,3356672]),(13112,[3356672,3356928]),(13649,[3494144,3494400]),(13650,[3494400,3494656]),(13651,[3494656,3494912]),(13652,[3494912,3495168]),(13653,[3495168,3495424]),(14563,[3728128,3728384])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zp: zn.all (z7q 100 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zo: (List.foldl (fun n p=>n+zg z76 z8a w76 76 6050210285 p.2) 0 zn) = 48647099712:= by decide +kernel
def zq:List (Nat×List Nat):= [(14564,[3728384,3728640]),(14565,[3728640,3728896]),(15019,[3844864,3845120]),(15020,[3845120,3845376]),(15121,[3870976,3871232]),(15122,[3871232,3871488]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(15125,[3872000,3872256]),(15126,[3872256,3872512]),(15602,[3994112,3994368]),(15603,[3994368,3994624]),(15604,[3994624,3994880]),(15605,[3994880,3995136]),(15941,[4080896,4081152]),(16368,[4190208,4190464]),(16369,[4190464,4190720]),(16370,[4190720,4190976]),(16371,[4190976,4191232]),(16372,[4191232,4191488]),(16373,[4191488,4191744]),(16374,[4191744,4192000]),(16375,[4192000,4192256]),(16376,[4192256,4192512]),(16377,[4192512,4192768])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zs: zq.all (z7q 100 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zr: (List.foldl (fun n p=>n+zg z76 z8a w76 76 6050210285 p.2) 0 zq) = 353986304:= by decide +kernel
def zt:List (Nat×List Nat):= [(16378,[4192768,4193024]),(16379,[4193024,4193280]),(16380,[4193280,4193408,4193536]),(16381,[4193536,4193664,4193728,4193792]),(16382,[4193792,4193856,4193888,4193920,4193952,4193984,4194016,4194032,4194048]),(16383,[4194048,4194064,4194080,4194096,4194112,4194128,4194144,4194176,4194208,4194240,4194304]),(16384,[4194304,4194560]),(16385,[4194560,4194816]),(17712,[4534272,4534528]),(17747,[4543232,4543488]),(17748,[4543488,4543744]),(20162,[5161472,5161728]),(20163,[5161728,5161984]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20166,[5162496,5162752]),(20167,[5162752,5163008]),(20473,[5241088,5241344]),(20474,[5241344,5241600]),(20475,[5241600,5241856]),(20476,[5241856,5242112]),(20477,[5242112,5242368]),(20478,[5242368,5242624]),(20479,[5242624,5242880]),(20480,[5242880,5243136])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zv: zt.all (z7q 100 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zu: (List.foldl (fun n p=>n+zg z76 z8a w76 76 6050210285 p.2) 0 zt) = 639228307936:= by decide +kernel
def zw:List (Nat×List Nat):= [(21296,[5451776,5452032]),(21297,[5452032,5452288]),(21298,[5452288,5452544]),(21837,[5590272,5590528]),(21838,[5590528,5590784]),(21839,[5590784,5591040]),(21840,[5591040,5591296]),(21841,[5591296,5591552]),(21842,[5591552,5591808]),(21843,[5591808,5592064]),(23664,[6057984,6058240]),(29125,[7456000,7456256]),(29126,[7456256,7456512]),(29378,[7520768,7521024]),(29488,[7548928,7549184]),(29489,[7549184,7549440]),(29490,[7549440,7549696])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zy: zw.all (z7q 100 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zx: (List.foldl (fun n p=>n+zg z76 z8a w76 76 6050210285 p.2) 0 zw) = 36936448:= by decide +kernel
def data:= zh ++ zk ++ zn ++ zq ++ zt ++ zw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2812721249955+13107*D)≤534*D*R:= by decide +kernel
end Zh
namespace Zi
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[73,78,84,95,106,118,129,141,152,164,187,210,256]),(1,[256,384,512]),(2,[512,768]),(3,[768,1024]),(4,[1024,1280]),(5,[1280,1536]),(6,[1536,1792]),(3120,[798720,798976]),(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5042,[1290752,1291008]),(5458,[1397248,1397504]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(8190,[2096640,2096896]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(12290,[3146240,3146496]),(12291,[3146496,3146752]),(12482,[3195392,3195648]),(13104,[3354624,3354880]),(13105,[3354880,3355136]),(13106,[3355136,3355264,3355392]),(13107,[3355392,3355520,3355648])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 73 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w85 85 10461785966 p.2) 0 zh) = 2487946963309:= by decide +kernel
def zk:List (Nat×List Nat):= [(13108,[3355648,3355904]),(13109,[3355904,3356160]),(13651,[3494656,3494912]),(13652,[3494912,3495168]),(15122,[3871232,3871488]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(15603,[3994368,3994624]),(15604,[3994624,3994880]),(16376,[4192256,4192512]),(16377,[4192512,4192768]),(16378,[4192768,4193024]),(16379,[4193024,4193280]),(16380,[4193280,4193536]),(16381,[4193536,4193664,4193792]),(16382,[4193792,4193920,4193984,4194016,4194048]),(16383,[4194048,4194080,4194112,4194144,4194176,4194240,4194304]),(16384,[4194304,4194560]),(20163,[5161728,5161984]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20476,[5241856,5242112]),(20477,[5242112,5242368]),(20478,[5242368,5242624]),(20479,[5242624,5242880])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 73 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w85 85 10461785966 p.2) 0 zk) = 317886961376:= by decide +kernel
def zn:List (Nat×List Nat):= [(21841,[5591296,5591552]),(21842,[5591552,5591808]),(21843,[5591808,5592064])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zp: zn.all (z7q 73 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zo: (List.foldl (fun n p=>n+zg z76 z8a w85 85 10461785966 p.2) 0 zn) = 7347712:= by decide +kernel
def data:= zh ++ zk ++ zn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2805841272397+13107*D)≤534*D*R:= by decide +kernel
end Zi
namespace Zj
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[52,55,58,64,70,77,83,90,96,103,115,128,141,154,205,256]),(1,[256,512]),(2,[512,768]),(3,[768,1024]),(4,[1024,1280]),(5,[1280,1536]),(6,[1536,1792]),(3120,[798720,798976]),(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5042,[1290752,1291008]),(5458,[1397248,1397504]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(8190,[2096640,2096896]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(12290,[3146240,3146496]),(12291,[3146496,3146752]),(12482,[3195392,3195648]),(13104,[3354624,3354880]),(13105,[3354880,3355136]),(13106,[3355136,3355392]),(13107,[3355392,3355520,3355648])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 52 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w96 96 19304213649 p.2) 0 zh) = 2717096180919:= by decide +kernel
def zk:List (Nat×List Nat):= [(13108,[3355648,3355904]),(13109,[3355904,3356160]),(13651,[3494656,3494912]),(13652,[3494912,3495168]),(15122,[3871232,3871488]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(15603,[3994368,3994624]),(15604,[3994624,3994880]),(16376,[4192256,4192512]),(16377,[4192512,4192768]),(16378,[4192768,4193024]),(16379,[4193024,4193280]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4193920,4193984,4194048]),(16383,[4194048,4194112,4194144,4194176,4194208,4194240,4194304]),(16384,[4194304,4194560]),(20163,[5161728,5161984]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20476,[5241856,5242112]),(20477,[5242112,5242368]),(20478,[5242368,5242624]),(20479,[5242624,5242880])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 52 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w96 96 19304213649 p.2) 0 zk) = 102457193984:= by decide +kernel
def zn:List (Nat×List Nat):= [(21841,[5591296,5591552]),(21842,[5591552,5591808]),(21843,[5591808,5592064])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zp: zn.all (z7q 52 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zo: (List.foldl (fun n p=>n+zg z76 z8a w96 96 19304213649 p.2) 0 zn) = 1786880:= by decide +kernel
def data:= zh ++ zk ++ zn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2819555161783+13107*D)≤534*D*R:= by decide +kernel
end Zj
namespace Z2
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[44,57,70,97,150,256]),(1,[256,512]),(2,[512,768]),(3,[768,1024]),(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(13105,[3354880,3355136]),(13106,[3355136,3355392]),(13107,[3355392,3355648]),(13108,[3355648,3355904]),(13652,[3494912,3495168]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(16379,[4193024,4193280]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4194048]),(16383,[4194048,4194176,4194304]),(16384,[4194304,4194560]),(20164,[5161984,5162240])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 44 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w110 110 26476109213 p.2) 0 zh) = 2629683005170:= by decide +kernel
def zk:List (Nat×List Nat):= [(20165,[5162240,5162496]),(20478,[5242368,5242624]),(20479,[5242624,5242880]),(21843,[5591808,5592064])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 44 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w110 110 26476109213 p.2) 0 zk) = 207784448:= by decide +kernel
def data:= zh ++ zk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2629890789618+13107*D)≤534*D*R:= by decide +kernel
end Z2
namespace Z3
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[36,49,63,91,146,256]),(1,[256,512]),(2,[512,768]),(3,[768,1024]),(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(13105,[3354880,3355136]),(13106,[3355136,3355392]),(13107,[3355392,3355648]),(13108,[3355648,3355904]),(13652,[3494912,3495168]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(16379,[4193024,4193280]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4194048]),(16383,[4194048,4194176,4194304]),(16384,[4194304,4194560]),(20164,[5161984,5162240])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 36 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w118 118 36855460329 p.2) 0 zh) = 2677590824781:= by decide +kernel
def zk:List (Nat×List Nat):= [(20165,[5162240,5162496]),(20478,[5242368,5242624]),(20479,[5242624,5242880]),(21843,[5591808,5592064])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 36 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w118 118 36855460329 p.2) 0 zk) = 172696576:= by decide +kernel
def data:= zh ++ zk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2677763521357+13107*D)≤534*D*R:= by decide +kernel
end Z3
namespace Z4
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[30,44,58,86,143,256]),(1,[256,512]),(2,[512,768]),(3,[768,1024]),(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(13105,[3354880,3355136]),(13106,[3355136,3355392]),(13107,[3355392,3355648]),(13108,[3355648,3355904]),(13652,[3494912,3495168]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(16379,[4193024,4193280]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4194048]),(16383,[4194048,4194176,4194304]),(16384,[4194304,4194560]),(20164,[5161984,5162240])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 30 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w127 127 51835540302 p.2) 0 zh) = 2762583478281:= by decide +kernel
def zk:List (Nat×List Nat):= [(20165,[5162240,5162496]),(20478,[5242368,5242624]),(20479,[5242624,5242880]),(21843,[5591808,5592064])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 30 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w127 127 51835540302 p.2) 0 zk) = 146958336:= by decide +kernel
def data:= zh ++ zk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2762730436617+13107*D)≤534*D*R:= by decide +kernel
end Z4
namespace Z5
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[25,32,39,53,82,140,256]),(1,[256,512]),(2,[512,768]),(3,[768,1024]),(5040,[1290240,1290496]),(5041,[1290496,1290752]),(5459,[1397504,1397760]),(5460,[1397760,1398016]),(5461,[1398016,1398272]),(12288,[3145728,3145984]),(12289,[3145984,3146240]),(13105,[3354880,3355136]),(13106,[3355136,3355392]),(13107,[3355392,3355648]),(13108,[3355648,3355904]),(13652,[3494912,3495168]),(15123,[3871488,3871744]),(15124,[3871744,3872000]),(16379,[4193024,4193280]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4194048]),(16383,[4194048,4194176,4194304]),(16384,[4194304,4194560]),(20164,[5161984,5162240])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 25 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w137 137 71172588822 p.2) 0 zh) = 2399014724012:= by decide +kernel
def zk:List (Nat×List Nat):= [(20165,[5162240,5162496]),(20478,[5242368,5242624]),(20479,[5242624,5242880]),(21843,[5591808,5592064])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zm: zk.all (z7q 25 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zl: (List.foldl (fun n p=>n+zg z76 z8a w137 137 71172588822 p.2) 0 zk) = 125814528:= by decide +kernel
def data:= zh ++ zk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2399140538540+13107*D)≤534*D*R:= by decide +kernel
end Z5
namespace Z6
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[21,28,35,50,79,138,256]),(1,[256,512]),(2,[512,768]),(5041,[1290496,1290752]),(5460,[1397760,1398016]),(12288,[3145728,3145984]),(13106,[3355136,3355392]),(13107,[3355392,3355648]),(13108,[3355648,3355904]),(15123,[3871488,3871744]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4194048]),(16383,[4194048,4194176,4194304]),(16384,[4194304,4194560]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20479,[5242624,5242880]),(21844,[5592064,5592320])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 21 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w147 147 98478552661 p.2) 0 zh) = 2526036631914:= by decide +kernel
def data:= zh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2526036631914+13107*D)≤534*D*R:= by decide +kernel
end Z6
namespace Z7
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[17,24,31,46,76,136,256]),(1,[256,512]),(2,[512,768]),(5041,[1290496,1290752]),(5460,[1397760,1398016]),(12288,[3145728,3145984]),(13106,[3355136,3355392]),(13107,[3355392,3355520,3355648]),(13108,[3355648,3355904]),(15123,[3871488,3871744]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4194048]),(16383,[4194048,4194176,4194304]),(16384,[4194304,4194560]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20479,[5242624,5242880]),(21844,[5592064,5592320])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 17 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w158 158 136900435710 p.2) 0 zh) = 2562895623807:= by decide +kernel
def data:= zh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2562895623807+13107*D)≤534*D*R:= by decide +kernel
end Z7
namespace Z8
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[14,21,29,44,74,135,256]),(1,[256,512]),(2,[512,768]),(5041,[1290496,1290752]),(5460,[1397760,1398016]),(12288,[3145728,3145984]),(13106,[3355136,3355392]),(13107,[3355392,3355520,3355648]),(13108,[3355648,3355904]),(15123,[3871488,3871744]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4194048]),(16383,[4194048,4194176,4194304]),(16384,[4194304,4194560]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20479,[5242624,5242880]),(21844,[5592064,5592320])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 14 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w170 170 186082653079 p.2) 0 zh) = 2781811157012:= by decide +kernel
def data:= zh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2781811157012+13107*D)≤534*D*R:= by decide +kernel
end Z8
namespace Z9
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[12,15,19,27,42,73,134,256]),(1,[256,512]),(2,[512,768]),(5041,[1290496,1290752]),(5460,[1397760,1398016]),(12288,[3145728,3145984]),(13106,[3355136,3355392]),(13107,[3355392,3355648]),(15123,[3871488,3871744]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4194048]),(16383,[4194048,4194176,4194240,4194304]),(16384,[4194304,4194560]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20479,[5242624,5242880]),(21844,[5592064,5592320])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 12 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w182 182 253828656541 p.2) 0 zh) = 2484351636574:= by decide +kernel
def data:= zh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2484351636574+13107*D)≤534*D*R:= by decide +kernel
end Z9
namespace Za
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[10,13,17,25,40,71,133,256]),(1,[256,512]),(2,[512,768]),(5041,[1290496,1290752]),(5460,[1397760,1398016]),(12288,[3145728,3145984]),(13106,[3355136,3355392]),(13107,[3355392,3355648]),(15123,[3871488,3871744]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4194048]),(16383,[4194048,4194176,4194240,4194304]),(16384,[4194304,4194560]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20479,[5242624,5242880]),(21844,[5592064,5592320])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 10 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w195 195 354300299550 p.2) 0 zh) = 2752305441020:= by decide +kernel
def data:= zh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2752305441020+13107*D)≤534*D*R:= by decide +kernel
end Za
namespace Zb
open Z2r Z2u
def zh:List (Nat×List Nat):= [(0,[8,11,15,23,39,70,132,256]),(1,[256,512]),(2,[512,768]),(5041,[1290496,1290752]),(5460,[1397760,1398016]),(12288,[3145728,3145984]),(13106,[3355136,3355392]),(13107,[3355392,3355520,3355648]),(15123,[3871488,3871744]),(16380,[4193280,4193536]),(16381,[4193536,4193792]),(16382,[4193792,4194048]),(16383,[4194048,4194176,4194240,4194304]),(16384,[4194304,4194560]),(20164,[5161984,5162240]),(20165,[5162240,5162496]),(20479,[5242624,5242880]),(21844,[5592064,5592320])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zj: zh.all (z7q 8 256)=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zi: (List.foldl (fun n p=>n+zg z76 z8a w210 210 483288438055 p.2) 0 zh) = 2460349195553:= by decide +kernel
def data:= zh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7p: 100*(2*2460349195553+13107*D)≤534*D*R:= by decide +kernel
end Zb
namespace Z2t
open Z2r
def z63:= (Z1c.bad0.map (fun j=>j+0)) ++ (Z1c.bad1.map (fun j=>j+4096)) ++ (Z1c.bad2.map (fun j=>j+8192)) ++ (Z1c.bad3.map (fun j=>j+12288)) ++ (Z1c.bad4.map (fun j=>j+16384)) ++ (Z1c.bad5.map (fun j=>j+20480)) ++ (Z1c.bad6.map (fun j=>j+24576)) ++ (Z1c.bad7.map (fun j=>j+28672))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound64: z63.all (fun j=>decide (j<32768))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodup64: z63.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1z: Z1c.bad0.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3b: Z1c.bad0.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z20: Z1c.bad1.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3c: Z1c.bad1.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z21: Z1c.bad2.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3d: Z1c.bad2.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z22: Z1c.bad3.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3e: Z1c.bad3.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23: Z1c.bad4.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3f: Z1c.bad4.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z24: Z1c.bad5.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3g: Z1c.bad5.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z25: Z1c.bad6.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3h: Z1c.bad6.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z26: Z1c.bad7.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3i: Z1c.bad7.Nodup:= by decide +kernel
def z64:= (Z1d.bad0.map (fun j=>j+0)) ++ (Z1d.bad1.map (fun j=>j+4096)) ++ (Z1d.bad2.map (fun j=>j+8192)) ++ (Z1d.bad3.map (fun j=>j+12288)) ++ (Z1d.bad4.map (fun j=>j+16384)) ++ (Z1d.bad5.map (fun j=>j+20480)) ++ (Z1d.bad6.map (fun j=>j+24576)) ++ (Z1d.bad7.map (fun j=>j+28672))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound70: z64.all (fun j=>decide (j<32768))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodup70: z64.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z27: Z1d.bad0.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3j: Z1d.bad0.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z28: Z1d.bad1.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3k: Z1d.bad1.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z29: Z1d.bad2.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3l: Z1d.bad2.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2a: Z1d.bad3.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3m: Z1d.bad3.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2b: Z1d.bad4.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3n: Z1d.bad4.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2c: Z1d.bad5.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3o: Z1d.bad5.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2d: Z1d.bad6.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3p: Z1d.bad6.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2e: Z1d.bad7.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3q: Z1d.bad7.Nodup:= by decide +kernel
def z65:= (Z1e.bad0.map (fun j=>j+0)) ++ (Z1e.bad1.map (fun j=>j+4096)) ++ (Z1e.bad2.map (fun j=>j+8192)) ++ (Z1e.bad3.map (fun j=>j+12288)) ++ (Z1e.bad4.map (fun j=>j+16384)) ++ (Z1e.bad5.map (fun j=>j+20480)) ++ (Z1e.bad6.map (fun j=>j+24576)) ++ (Z1e.bad7.map (fun j=>j+28672))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound85: z65.all (fun j=>decide (j<32768))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodup85: z65.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2f: Z1e.bad0.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3r: Z1e.bad0.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2g: Z1e.bad1.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3s: Z1e.bad1.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2h: Z1e.bad2.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3t: Z1e.bad2.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2i: Z1e.bad3.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3u: Z1e.bad3.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2j: Z1e.bad4.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3v: Z1e.bad4.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2k: Z1e.bad5.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3w: Z1e.bad5.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2l: Z1e.bad6.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3x: Z1e.bad6.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2m: Z1e.bad7.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3y: Z1e.bad7.Nodup:= by decide +kernel
def z60:= (Z19.bad0.map (fun j=>j+0)) ++ (Z19.bad1.map (fun j=>j+4096)) ++ (Z19.bad2.map (fun j=>j+8192)) ++ (Z19.bad3.map (fun j=>j+12288)) ++ (Z19.bad4.map (fun j=>j+16384)) ++ (Z19.bad5.map (fun j=>j+20480)) ++ (Z19.bad6.map (fun j=>j+24576)) ++ (Z19.bad7.map (fun j=>j+28672))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound110: z60.all (fun j=>decide (j<32768))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodup110: z60.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1b: Z19.bad0.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2n: Z19.bad0.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1c: Z19.bad1.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2o: Z19.bad1.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1d: Z19.bad2.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2p: Z19.bad2.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1e: Z19.bad3.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2q: Z19.bad3.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1f: Z19.bad4.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2r: Z19.bad4.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1g: Z19.bad5.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2s: Z19.bad5.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1h: Z19.bad6.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2t: Z19.bad6.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1i: Z19.bad7.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2u: Z19.bad7.Nodup:= by decide +kernel
def z61:= (Z1a.bad0.map (fun j=>j+0)) ++ (Z1a.bad1.map (fun j=>j+4096)) ++ (Z1a.bad2.map (fun j=>j+8192)) ++ (Z1a.bad3.map (fun j=>j+12288)) ++ (Z1a.bad4.map (fun j=>j+16384)) ++ (Z1a.bad5.map (fun j=>j+20480)) ++ (Z1a.bad6.map (fun j=>j+24576)) ++ (Z1a.bad7.map (fun j=>j+28672))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound147: z61.all (fun j=>decide (j<32768))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodup147: z61.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1j: Z1a.bad0.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2v: Z1a.bad0.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1k: Z1a.bad1.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2w: Z1a.bad1.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1l: Z1a.bad2.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2x: Z1a.bad2.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1m: Z1a.bad3.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2y: Z1a.bad3.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1n: Z1a.bad4.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z2z: Z1a.bad4.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1o: Z1a.bad5.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z30: Z1a.bad5.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1p: Z1a.bad6.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z31: Z1a.bad6.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1q: Z1a.bad7.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z32: Z1a.bad7.Nodup:= by decide +kernel
def z62:= (Z1b.bad0.map (fun j=>j+0)) ++ (Z1b.bad1.map (fun j=>j+4096)) ++ (Z1b.bad2.map (fun j=>j+8192)) ++ (Z1b.bad3.map (fun j=>j+12288)) ++ (Z1b.bad4.map (fun j=>j+16384)) ++ (Z1b.bad5.map (fun j=>j+20480)) ++ (Z1b.bad6.map (fun j=>j+24576)) ++ (Z1b.bad7.map (fun j=>j+28672))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound182: z62.all (fun j=>decide (j<32768))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodup182: z62.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1r: Z1b.bad0.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z33: Z1b.bad0.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1s: Z1b.bad1.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z34: Z1b.bad1.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1t: Z1b.bad2.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z35: Z1b.bad2.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1u: Z1b.bad3.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z36: Z1b.bad3.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1v: Z1b.bad4.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z37: Z1b.bad4.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1w: Z1b.bad5.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z38: Z1b.bad5.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1x: Z1b.bad6.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z39: Z1b.bad6.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1y: Z1b.bad7.all (fun j=>decide (j<4096))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z3a: Z1b.bad7.Nodup:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4s: Zc.data.map Prod.fst=z63:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4t: Zd.data.map Prod.fst=z63:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4u: Ze.data.map Prod.fst=z63:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4v: Zf.data.map Prod.fst=z63:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4w: Zg.data.map Prod.fst=z64:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4x: Zh.data.map Prod.fst=z64:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4y: Zi.data.map Prod.fst=z65:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4z: Zj.data.map Prod.fst=z65:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4i: Z2.data.map Prod.fst=z60:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4j: Z3.data.map Prod.fst=z60:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4k: Z4.data.map Prod.fst=z60:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4l: Z5.data.map Prod.fst=z60:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4m: Z6.data.map Prod.fst=z61:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4n: Z7.data.map Prod.fst=z61:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4o: Z8.data.map Prod.fst=z61:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4p: Z9.data.map Prod.fst=z62:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4q: Za.data.map Prod.fst=z62:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4r: Zb.data.map Prod.fst=z62:= by decide +kernel
end Z2t
namespace Z2d
open Z2r Z2u Z2t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5s: Zc.data.all (fun p=>decide (195≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z82: (List.range 256).all (fun j=>decide (get 32 w64 j≤ Q))=true:= by decide +kernel
def cost64:Nat:= 2822129956437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5t: Zd.data.all (fun p=>decide (188≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z83: (List.range 260).all (fun j=>decide (get 32 w65 j≤ Q))=true:= by decide +kernel
def cost65:Nat:= 2816597298174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5u: Ze.data.all (fun p=>decide (174≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z84: (List.range 264).all (fun j=>decide (get 32 w66 j≤ Q))=true:= by decide +kernel
def cost66:Nat:= 2816113492268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5v: Zf.data.all (fun p=>decide (162≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z85: (List.range 272).all (fun j=>decide (get 32 w68 j≤ Q))=true:= by decide +kernel
def cost68:Nat:= 2823577038080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5w: Zg.data.all (fun p=>decide (132≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z86: (List.range 280).all (fun j=>decide (get 32 w70 j≤ Q))=true:= by decide +kernel
def cost70:Nat:= 2814674562586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5x: Zh.data.all (fun p=>decide (100≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z87: (List.range 304).all (fun j=>decide (get 32 w76 j≤ Q))=true:= by decide +kernel
def cost76:Nat:= 2812721249955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5y: Zi.data.all (fun p=>decide (73≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z88: (List.range 340).all (fun j=>decide (get 32 w85 j≤ Q))=true:= by decide +kernel
def cost85:Nat:= 2805841272397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5z: Zj.data.all (fun p=>decide (52≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z89: (List.range 384).all (fun j=>decide (get 32 w96 j≤ Q))=true:= by decide +kernel
def cost96:Nat:= 2819555161783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5i: Z2.data.all (fun p=>decide (44≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7s: (List.range 440).all (fun j=>decide (get 32 w110 j≤ Q))=true:= by decide +kernel
def cost110:Nat:= 2629890789618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5j: Z3.data.all (fun p=>decide (36≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7t: (List.range 472).all (fun j=>decide (get 32 w118 j≤ Q))=true:= by decide +kernel
def cost118:Nat:= 2677763521357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5k: Z4.data.all (fun p=>decide (30≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7u: (List.range 508).all (fun j=>decide (get 32 w127 j≤ Q))=true:= by decide +kernel
def cost127:Nat:= 2762730436617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5l: Z5.data.all (fun p=>decide (25≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7v: (List.range 548).all (fun j=>decide (get 32 w137 j≤ Q))=true:= by decide +kernel
def cost137:Nat:= 2399140538540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5m: Z6.data.all (fun p=>decide (21≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7w: (List.range 588).all (fun j=>decide (get 32 w147 j≤ Q))=true:= by decide +kernel
def cost147:Nat:= 2526036631914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5n: Z7.data.all (fun p=>decide (17≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7x: (List.range 632).all (fun j=>decide (get 32 w158 j≤ Q))=true:= by decide +kernel
def cost158:Nat:= 2562895623807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5o: Z8.data.all (fun p=>decide (14≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7y: (List.range 680).all (fun j=>decide (get 32 w170 j≤ Q))=true:= by decide +kernel
def cost170:Nat:= 2781811157012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5p: Z9.data.all (fun p=>decide (12≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z7z: (List.range 728).all (fun j=>decide (get 32 w182 j≤ Q))=true:= by decide +kernel
def cost182:Nat:= 2484351636574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5q: Za.data.all (fun p=>decide (10≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z80: (List.range 780).all (fun j=>decide (get 32 w195 j≤ Q))=true:= by decide +kernel
def cost195:Nat:= 2752305441020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5r: Zb.data.all (fun p=>decide (8≤(p.1+1)*256))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z81: (List.range 840).all (fun j=>decide (get 32 w210 j≤ Q))=true:= by decide +kernel
def cost210:Nat:= 2460349195553
end Z2d
namespace Z2q
open Real Complex Finset Set MeasureTheory Z2r Z2u Z2l
open Zl Zk Z2a Z2j Z1t
open scoped Interval
noncomputable section
lemma sum_list_nodup (l:List ℕ) (f:ℕ→ℝ) (hn:l.Nodup):
    ∑ j∈l.toFinset,f j=(l.map f).sum:= by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hnot:= (List.nodup_cons.mp hn).1
    rw [List.toFinset_cons,sum_insert (by simpa using hnot),List.map_cons,List.sum_cons,ih (List.nodup_cons.mp hn).2]
lemma sum_map_indices (l:List (ℕ×List ℕ)) (f:ℕ→ℝ):
    ((l.map Prod.fst).map f).sum = (l.map (fun p=>f p.1)).sum:= by rw [List.map_map]; rfl
lemma scale_cont (M:ℝ) (K:ℕ): Continuous (scaled M K):= by
  unfold scaled
  exact continuous_const.mul ((G_norm_cont M K).comp (continuous_const.mul continuous_id))
lemma scale_nonneg (M:ℝ) (K:ℕ) (x:ℝ): 0≤ scaled M K x:= by unfold scaled; positivity
set_option maxRecDepth 10000 in
set_option maxHeartbeats 500000 in
lemma z9 (M:ℝ) (K a weights cut norm bulk cost:ℕ) (bad:List ℕ) (data:List (ℕ×List ℕ))
    (hM:64≤ M) (ha:0<a) (haM:(a:ℝ)≤ M) (hK:4*a≤ K)
    (hcut:cut≤ D/2) (hNorm:4*Real.pi*M^4*Real.sqrt M≤ norm)
    (hW:(List.range (4*a)).all (fun i=>get 32 weights i==z7r a (i+1))=true)
    (hbad:∀ j∈bad,j<32768) (hn:bad.Nodup) (hidx:data.map Prod.fst=bad)
    (hData:∀ p∈data,z7q cut 256 p=true)
    (hEnd:∀ p∈data,cut≤(p.1+1)*256)
    (hcost:data.foldl (fun n p=>n+zg z76 z8a weights a norm p.2) 0=cost)
    (hgood:∀ j<32768,j∉bad→cut≤(j+1)*256→∀ x∈Icc (pts cut j) (pts cut (j+1)),scaled M K x≤(bulk:ℝ)/R)
    (hnum:100*(2*cost+bulk*D)≤ 534*D*R):
    (∫ x in (cut:ℝ)/D..1/2,scaled M K x)≤ 2.67:= by
  let f:ℝ→ℝ:=fun x=>(R:ℝ)*scaled M K x
  have hf:Continuous f:=continuous_const.mul (scale_cont M K)
  have hpt: ∀ p∈data,∀ t∈pairs p.2,∀ x∈Icc ((t.1:ℝ)/D) ((t.2:ℝ)/D),
      f x≤(rate z76 z8a weights a norm t.1 t.2:ℝ):= by
    intro p hp t ht x hx
    have hv:=hData p hp
    unfold z7q at hv
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at hv
    have hle:t.1≤ t.2:=hv.2 t ht
    have hh:= z75 a weights norm t.1 t.2 K ha hle M x haM hK hx.1 hx.2 hNorm hW
    unfold f
    have hR:0<(R:ℝ):=by positivity
    have hh':scaled M K x*(R:ℝ)≤(rate z76 z8a weights a norm t.1 t.2:ℝ):=(le_div_iff₀ hR).mp hh
    linarith only [hh']
  have hcells:=list_cost f z76 z8a weights a norm cut data hf hData hEnd hpt
  rw [hcost] at hcells
  have hsum: (∑ j∈bad.toFinset,∫ x in pts cut j..pts cut (j+1),f x)≤(cost:ℝ)/D:= by
    rw [sum_list_nodup bad _ hn,←hidx,sum_map_indices]
    exact hcells
  have hbadFin: bad.toFinset⊆range 32768:= by
    intro j hj
    rw [Finset.mem_range]
    exact hbad j (by simpa using hj)
  have hbulk: ∀ j∈range 32768,j∉bad.toFinset→cut≤(j+1)*256→∀ x∈Icc (pts cut j) (pts cut (j+1)),f x≤(bulk:ℝ):= by
    intro j hj hnot hEnd x hx
    have hh:=hgood j (Finset.mem_range.mp hj) (by simpa using hnot) hEnd x hx
    unfold f
    have hR:0<(R:ℝ):=by positivity
    have hh':scaled M K x*(R:ℝ)≤(bulk:ℝ):=(le_div_iff₀ hR).mp hh
    linarith only [hh']
  have hi:= partition_cost f cut hcut hf bad.toFinset hbadFin (bulk:ℝ) (by positivity) hbulk ((cost:ℝ)/D) hsum
  unfold f at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have hnumR: 100*(2*(cost:ℝ)+(bulk:ℝ)*D)≤ 534*(D:ℝ)*R:=by exact_mod_cast hnum
  have hR:0<(R:ℝ):=by positivity
  have hD:0<(D:ℝ):=by positivity
  have hh: (cost:ℝ)/D+(bulk:ℝ)/2≤ 2.67*(R:ℝ):= by
    have he: (cost:ℝ)/D+(bulk:ℝ)/2=(2*(cost:ℝ)+(bulk:ℝ)*D)/(2*(D:ℝ)):= by field_simp [hD.ne'] <;> ring
    rw [he]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      2*(cost:ℝ)+(bulk:ℝ)*D ≤ (534*(D:ℝ)*(R:ℝ))/100:= by
        apply (le_div_iff₀ (by norm_num: (0:ℝ)<100)).mpr
        rw [mul_comm _ (100:ℝ)]
        exact hnumR
      _ = 2.67*(R:ℝ)*(2*(D:ℝ)):= by ring
  apply (mul_le_mul_iff_right₀ hR).mp
  exact hi.trans (by simpa only [mul_comm] using hh)
set_option maxHeartbeats 500000 in
lemma z3z (M:ℝ) (K:ℕ) (cut:ℕ) (hM:64≤ M)
    (hcut:(cut:ℝ)/D≤ 2.5/(2*Real.pi*sc M))
    (hi:(∫ x in (cut:ℝ)/D..1/2,scaled M K x)≤ 2.67):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hs:0<sc M:=sc_pos M hM0
  have h2π:0<2*Real.pi:=by positivity
  have hsc: 1≤ sc M:= by
    unfold sc
    have h1:1≤ M^2:=by nlinarith
    have h2:1≤ Real.sqrt M:=by rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [mul_le_mul h1 h2 (by norm_num:(0:ℝ)≤ 1) (by positivity:0≤ M^2)]
  have hhalf: 2.5/(2*Real.pi*sc M)≤ 1/2:= by
    apply (div_le_iff₀ (mul_pos h2π hs)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsc Real.pi_pos.le,Real.pi_gt_three]
  have hmono:= intervalIntegral.integral_mono_interval hcut hhalf (by rfl: (1/2:ℝ)≤ 1/2)
    (Filter.Eventually.of_forall (scale_nonneg M K)) (show IntervalIntegrable (scaled M K) volume ((cut:ℝ)/D) (1/2) from (scale_cont M K).intervalIntegrable _ _)
  have h:= hmono.trans hi
  unfold scaled at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (fun θ=>‖G M K θ‖) h2π.ne',smul_eq_mul] at h
  have hL: 2.5/(2*Real.pi*sc M)*(2*Real.pi)=2.5/sc M:= by field_simp [hs.ne',Real.pi_pos.ne'] <;> ring
  have hR: (1/2:ℝ)*(2*Real.pi)=Real.pi:= by ring
  rw [mul_comm (2*Real.pi) (2.5/(2*Real.pi*sc M)),mul_comm (2*Real.pi) (1/2),hL,hR] at h
  have hc: 4*Real.pi*M^4*Real.sqrt M*(2*Real.pi)⁻¹=2*(M^2*sc M):= by unfold sc; field_simp [Real.pi_pos.ne'] <;> ring
  rw [←mul_assoc,hc,mul_assoc] at h
  linarith only [h]
end
end Z2q
namespace Z1k
open Finset Set Real Z2r Z2u Z2v
open Z1f Z1j Z1i Z2l Zl
noncomputable section
def global (bads:ℕ→List ℕ):List ℕ:=
  (List.range 8).flatMap (fun i=>(bads i).map (fun j=>j+4096*i))
set_option maxRecDepth 10000 in
lemma local_fit (W start j:ℕ) (hW:∀ k<160,get 32 W k≤ Q):
    localSum z76 z8a W start 160 j<G:= by
  unfold localSum localTerm
  have hh: (∑ k∈range 160,term z76 z8a W (k+1)
      (level ((start+j)*256) ((start+j+1)*256) (k+1) 32*256/32))≤∑ k∈range 160,8*Q:= by
    apply sum_le_sum
    intro k hk
    have hLev:=level_le ((start+j)*256) ((start+j+1)*256) (k+1) 32
    have hJ:level ((start+j)*256) ((start+j+1)*256) (k+1) 32*256/32≤ 256:=by omega
    exact Z2v.term_bound W (k+1) _ (by simpa using hW k (mem_range.mp hk)) hJ
  exact hh.trans_lt (by decide)
set_option maxHeartbeats 500000 in
lemma z6i (a W norm T bulk cut:ℕ) (bads:ℕ→List ℕ)
    (hA:0<a) (hA160:160≤ 4*a)
    (hT:0<T) (hTG:T≤ G)
    (hWfit:∀ k<160,get 32 W k≤ Q)
    (hBnd:∀ i<8,∀ j∈bads i,j<4096)
    (hn:∀ i<8,(bads i).Nodup)
    (hmask:∀ i<8,z2 z76 z8a W 12 (4096*i) 256 160 32 T=z73 (bads i))
    (hbulk:normRate norm (2*Q) T=bulk)
    (M:ℝ) (K:ℕ) (hM:(a:ℝ)≤ M) (hK:160≤ K)
    (hNorm:4*Real.pi*M^4*Real.sqrt M≤ norm)
    (hW:(List.range (4*a)).all (fun i=>get 32 W i==z7r a (i+1))=true)
    (j:ℕ) (hj:j<32768) (hgood:j∉global bads)
    (hcut:cut≤(j+1)*256)
    (x:ℝ) (hx:x∈Icc (pts cut j) (pts cut (j+1))):
    scaled M K x≤(bulk:ℝ)/R:= by
  let i:=j/4096
  let l:=j%4096
  have hi:i<8:=by dsimp[i]; omega
  have hl:l<4096:=Nat.mod_lt _ (by decide)
  have hEq:j=4096*i+l:=by dsimp[i,l]; omega
  have hnloc:l∉bads i:=by
    intro hm
    apply hgood
    unfold global
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    apply List.mem_map.mpr
    exact ⟨l,hm,by omega⟩
  have hmono: ∀ k,1≤ k→k≤ 160→∀ v<32,
     term z76 z8a W k (v*256/32)≤ term z76 z8a W k ((v+1)*256/32):= by
    intro k hk hk' v hv
    apply term_mono W k _ _ (hWfit (k-1) (by omega)) (by omega) (by omega)
  have hT':= certified_good z76 z8a W 12 (4096*i) 160 T (bads i) hT hTG (by decide)
    (by norm_num; omega) hmono (fun k hk hk'=>term_zero W k)
    (fun j hj=>local_fit W _ _ hWfit) (hBnd i hi) (hn i hi) (hmask i hi) l (by simpa using hl) hnloc
  have hx1: (((4096*i+l)*256:ℕ):ℝ)/D≤ x:= by
    rw [←hEq]
    apply le_trans _ hx.1
    unfold pts
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right cut (j*256)) (by positivity)
  have hx2: x≤(((4096*i+l+1)*256:ℕ):ℝ)/D:= by
    rw [←hEq]
    have h:=hx.2
    rw [pts,max_eq_right hcut] at h
    exact h
  have h:=packed_rate a W norm (4096*i) l K T hA hA160 M x hM hK hx1 hx2 hNorm hW hT'
  rwa [hbulk] at h
end
end Z1k
namespace Z0
theorem shift {α:Type} (g:α→Nat) (xs:List α) (n:Nat): xs.foldl (fun s x=>s+g x) n=n+xs.foldl (fun s x=>s+g x) 0:= by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,Nat.zero_add]; rw [ih (n+g x),ih (g x)]; omega
theorem z1 {α:Type} (g:α→Nat) (xs ys:List α):
    (xs++ys).foldl (fun s x=>s+g x) 0=xs.foldl (fun s x=>s+g x) 0+ys.foldl (fun s x=>s+g x) 0:= by
  rw [List.foldl_append,shift]
theorem z0 {α:Type} (f:α→Bool) (xs ys:List α)
    (hx:xs.all f=true) (hy:ys.all f=true): (xs++ys).all f=true:= by
  rw [List.all_append,hx,hy]; rfl
theorem add_congr {a b c d: Nat} (h1:a=b) (h2:c=d): a+c=b+d:= by rw [h1,h2]
end Z0
namespace Z0
open Z2r Z2u
theorem z5a: Zc.data.all (z7q 195 256)=true:= by
  exact z0 (z7q 195 256) Zc.zh (Zc.zk ++ Zc.zn ++ Zc.zq ++ Zc.zt ++ Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18) Zc.zj (z0 (z7q 195 256) Zc.zk (Zc.zn ++ Zc.zq ++ Zc.zt ++ Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18) Zc.zm (z0 (z7q 195 256) Zc.zn (Zc.zq ++ Zc.zt ++ Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18) Zc.zp (z0 (z7q 195 256) Zc.zq (Zc.zt ++ Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18) Zc.zs (z0 (z7q 195 256) Zc.zt (Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18) Zc.zv (z0 (z7q 195 256) Zc.zw (Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18) Zc.zy (z0 (z7q 195 256) Zc.zz (Zc.z12 ++ Zc.z15 ++ Zc.z18) Zc.z11 (z0 (z7q 195 256) Zc.z12 (Zc.z15 ++ Zc.z18) Zc.z14 (z0 (z7q 195 256) Zc.z15 (Zc.z18) Zc.z17 (Zc.z1a)))))))))
set_option maxHeartbeats 500000 in
theorem z4a: (Zc.data.foldl (fun n p=>n+zg z76 z8a w64 64 1809236986 p.2) 0)=2822129956437:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w64 64 1809236986 p.2
  have h: (Zc.zh ++ Zc.zk ++ Zc.zn ++ Zc.zq ++ Zc.zt ++ Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18).foldl (fun s p=>s+g p) 0 = (863285490261+(347364096+(565672448+(2962408448+(143015242304+(1074341632+(1312507885472+(493150772256+(4996804096+223975424))))))))):= by
    exact (z1 g Zc.zh (Zc.zk ++ Zc.zn ++ Zc.zq ++ Zc.zt ++ Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18)).trans (add_congr Zc.zi ((z1 g Zc.zk (Zc.zn ++ Zc.zq ++ Zc.zt ++ Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18)).trans (add_congr Zc.zl ((z1 g Zc.zn (Zc.zq ++ Zc.zt ++ Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18)).trans (add_congr Zc.zo ((z1 g Zc.zq (Zc.zt ++ Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18)).trans (add_congr Zc.zr ((z1 g Zc.zt (Zc.zw ++ Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18)).trans (add_congr Zc.zu ((z1 g Zc.zw (Zc.zz ++ Zc.z12 ++ Zc.z15 ++ Zc.z18)).trans (add_congr Zc.zx ((z1 g Zc.zz (Zc.z12 ++ Zc.z15 ++ Zc.z18)).trans (add_congr Zc.z10 ((z1 g Zc.z12 (Zc.z15 ++ Zc.z18)).trans (add_congr Zc.z13 ((z1 g Zc.z15 (Zc.z18)).trans (add_congr Zc.z16 (Zc.z19))))))))))))))))))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z5b: Zd.data.all (z7q 188 256)=true:= by
  exact z0 (z7q 188 256) Zd.zh (Zd.zk ++ Zd.zn ++ Zd.zq ++ Zd.zt ++ Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18) Zd.zj (z0 (z7q 188 256) Zd.zk (Zd.zn ++ Zd.zq ++ Zd.zt ++ Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18) Zd.zm (z0 (z7q 188 256) Zd.zn (Zd.zq ++ Zd.zt ++ Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18) Zd.zp (z0 (z7q 188 256) Zd.zq (Zd.zt ++ Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18) Zd.zs (z0 (z7q 188 256) Zd.zt (Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18) Zd.zv (z0 (z7q 188 256) Zd.zw (Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18) Zd.zy (z0 (z7q 188 256) Zd.zz (Zd.z12 ++ Zd.z15 ++ Zd.z18) Zd.z11 (z0 (z7q 188 256) Zd.z12 (Zd.z15 ++ Zd.z18) Zd.z14 (z0 (z7q 188 256) Zd.z15 (Zd.z18) Zd.z17 (Zd.z1a)))))))))
set_option maxHeartbeats 500000 in
theorem z4b: (Zd.data.foldl (fun n p=>n+zg z76 z8a w65 65 1937904440 p.2) 0)=2816597298174:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w65 65 1937904440 p.2
  have h: (Zd.zh ++ Zd.zk ++ Zd.zn ++ Zd.zq ++ Zd.zt ++ Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18).foldl (fun s p=>s+g p) 0 = (884628413086+(294155008+(476634880+(2558444288+(143575068800+(913098752+(1268400894368+(511248361792+(4319489280+182737920))))))))):= by
    exact (z1 g Zd.zh (Zd.zk ++ Zd.zn ++ Zd.zq ++ Zd.zt ++ Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18)).trans (add_congr Zd.zi ((z1 g Zd.zk (Zd.zn ++ Zd.zq ++ Zd.zt ++ Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18)).trans (add_congr Zd.zl ((z1 g Zd.zn (Zd.zq ++ Zd.zt ++ Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18)).trans (add_congr Zd.zo ((z1 g Zd.zq (Zd.zt ++ Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18)).trans (add_congr Zd.zr ((z1 g Zd.zt (Zd.zw ++ Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18)).trans (add_congr Zd.zu ((z1 g Zd.zw (Zd.zz ++ Zd.z12 ++ Zd.z15 ++ Zd.z18)).trans (add_congr Zd.zx ((z1 g Zd.zz (Zd.z12 ++ Zd.z15 ++ Zd.z18)).trans (add_congr Zd.z10 ((z1 g Zd.z12 (Zd.z15 ++ Zd.z18)).trans (add_congr Zd.z13 ((z1 g Zd.z15 (Zd.z18)).trans (add_congr Zd.z16 (Zd.z19))))))))))))))))))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z5c: Ze.data.all (z7q 174 256)=true:= by
  exact z0 (z7q 174 256) Ze.zh (Ze.zk ++ Ze.zn ++ Ze.zq ++ Ze.zt ++ Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18) Ze.zj (z0 (z7q 174 256) Ze.zk (Ze.zn ++ Ze.zq ++ Ze.zt ++ Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18) Ze.zm (z0 (z7q 174 256) Ze.zn (Ze.zq ++ Ze.zt ++ Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18) Ze.zp (z0 (z7q 174 256) Ze.zq (Ze.zt ++ Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18) Ze.zs (z0 (z7q 174 256) Ze.zt (Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18) Ze.zv (z0 (z7q 174 256) Ze.zw (Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18) Ze.zy (z0 (z7q 174 256) Ze.zz (Ze.z12 ++ Ze.z15 ++ Ze.z18) Ze.z11 (z0 (z7q 174 256) Ze.z12 (Ze.z15 ++ Ze.z18) Ze.z14 (z0 (z7q 174 256) Ze.z15 (Ze.z18) Ze.z17 (Ze.z1a)))))))))
set_option maxHeartbeats 500000 in
theorem z4c: (Ze.data.foldl (fun n p=>n+zg z76 z8a w66 66 2216536973 p.2) 0)=2816113492268:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w66 66 2216536973 p.2
  have h: (Ze.zh ++ Ze.zk ++ Ze.zn ++ Ze.zq ++ Ze.zt ++ Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18).foldl (fun s p=>s+g p) 0 = (1052699920844+(267854592+(430046208+(2368816384+(109958352576+(830308096+(1132749905728+(512672875360+(3975932416+159480064))))))))):= by
    exact (z1 g Ze.zh (Ze.zk ++ Ze.zn ++ Ze.zq ++ Ze.zt ++ Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18)).trans (add_congr Ze.zi ((z1 g Ze.zk (Ze.zn ++ Ze.zq ++ Ze.zt ++ Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18)).trans (add_congr Ze.zl ((z1 g Ze.zn (Ze.zq ++ Ze.zt ++ Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18)).trans (add_congr Ze.zo ((z1 g Ze.zq (Ze.zt ++ Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18)).trans (add_congr Ze.zr ((z1 g Ze.zt (Ze.zw ++ Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18)).trans (add_congr Ze.zu ((z1 g Ze.zw (Ze.zz ++ Ze.z12 ++ Ze.z15 ++ Ze.z18)).trans (add_congr Ze.zx ((z1 g Ze.zz (Ze.z12 ++ Ze.z15 ++ Ze.z18)).trans (add_congr Ze.z10 ((z1 g Ze.z12 (Ze.z15 ++ Ze.z18)).trans (add_congr Ze.z13 ((z1 g Ze.z15 (Ze.z18)).trans (add_congr Ze.z16 (Ze.z19))))))))))))))))))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z5d: Zf.data.all (z7q 162 256)=true:= by
  exact z0 (z7q 162 256) Zf.zh (Zf.zk ++ Zf.zn ++ Zf.zq ++ Zf.zt ++ Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18) Zf.zj (z0 (z7q 162 256) Zf.zk (Zf.zn ++ Zf.zq ++ Zf.zt ++ Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18) Zf.zm (z0 (z7q 162 256) Zf.zn (Zf.zq ++ Zf.zt ++ Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18) Zf.zp (z0 (z7q 162 256) Zf.zq (Zf.zt ++ Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18) Zf.zs (z0 (z7q 162 256) Zf.zt (Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18) Zf.zv (z0 (z7q 162 256) Zf.zw (Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18) Zf.zy (z0 (z7q 162 256) Zf.zz (Zf.z12 ++ Zf.z15 ++ Zf.z18) Zf.z11 (z0 (z7q 162 256) Zf.z12 (Zf.z15 ++ Zf.z18) Zf.z14 (z0 (z7q 162 256) Zf.z15 (Zf.z18) Zf.z17 (Zf.z1a)))))))))
set_option maxHeartbeats 500000 in
theorem z4d: (Zf.data.foldl (fun n p=>n+zg z76 z8a w68 68 2525376858 p.2) 0)=2823577038080:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w68 68 2525376858 p.2
  have h: (Zf.zh ++ Zf.zk ++ Zf.zn ++ Zf.zq ++ Zf.zt ++ Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18).foldl (fun s p=>s+g p) 0 = (1134622723264+(195735808+(310017280+(1777036800+(173804350080+(605406976+(981305214272+(527858033792+(2991391488+107128320))))))))):= by
    exact (z1 g Zf.zh (Zf.zk ++ Zf.zn ++ Zf.zq ++ Zf.zt ++ Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18)).trans (add_congr Zf.zi ((z1 g Zf.zk (Zf.zn ++ Zf.zq ++ Zf.zt ++ Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18)).trans (add_congr Zf.zl ((z1 g Zf.zn (Zf.zq ++ Zf.zt ++ Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18)).trans (add_congr Zf.zo ((z1 g Zf.zq (Zf.zt ++ Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18)).trans (add_congr Zf.zr ((z1 g Zf.zt (Zf.zw ++ Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18)).trans (add_congr Zf.zu ((z1 g Zf.zw (Zf.zz ++ Zf.z12 ++ Zf.z15 ++ Zf.z18)).trans (add_congr Zf.zx ((z1 g Zf.zz (Zf.z12 ++ Zf.z15 ++ Zf.z18)).trans (add_congr Zf.z10 ((z1 g Zf.z12 (Zf.z15 ++ Zf.z18)).trans (add_congr Zf.z13 ((z1 g Zf.z15 (Zf.z18)).trans (add_congr Zf.z16 (Zf.z19))))))))))))))))))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z5e: Zg.data.all (z7q 132 256)=true:= by
  exact z0 (z7q 132 256) Zg.zh (Zg.zk ++ Zg.zn ++ Zg.zq ++ Zg.zt ++ Zg.zw) Zg.zj (z0 (z7q 132 256) Zg.zk (Zg.zn ++ Zg.zq ++ Zg.zt ++ Zg.zw) Zg.zm (z0 (z7q 132 256) Zg.zn (Zg.zq ++ Zg.zt ++ Zg.zw) Zg.zp (z0 (z7q 132 256) Zg.zq (Zg.zt ++ Zg.zw) Zg.zs (z0 (z7q 132 256) Zg.zt (Zg.zw) Zg.zv (Zg.zy)))))
theorem z4e: (Zg.data.foldl (fun n p=>n+zg z76 z8a w70 70 3656336010 p.2) 0)=2814674562586:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w70 70 3656336010 p.2
  have h: (Zg.zh ++ Zg.zk ++ Zg.zn ++ Zg.zq ++ Zg.zt ++ Zg.zw).foldl (fun s p=>s+g p) 0 = (1611304709098+(2162942208+(72832145216+(1003542784+(1127274028016+97195264))))):= by
    exact (z1 g Zg.zh (Zg.zk ++ Zg.zn ++ Zg.zq ++ Zg.zt ++ Zg.zw)).trans (add_congr Zg.zi ((z1 g Zg.zk (Zg.zn ++ Zg.zq ++ Zg.zt ++ Zg.zw)).trans (add_congr Zg.zl ((z1 g Zg.zn (Zg.zq ++ Zg.zt ++ Zg.zw)).trans (add_congr Zg.zo ((z1 g Zg.zq (Zg.zt ++ Zg.zw)).trans (add_congr Zg.zr ((z1 g Zg.zt (Zg.zw)).trans (add_congr Zg.zu (Zg.zx))))))))))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z5f: Zh.data.all (z7q 100 256)=true:= by
  exact z0 (z7q 100 256) Zh.zh (Zh.zk ++ Zh.zn ++ Zh.zq ++ Zh.zt ++ Zh.zw) Zh.zj (z0 (z7q 100 256) Zh.zk (Zh.zn ++ Zh.zq ++ Zh.zt ++ Zh.zw) Zh.zm (z0 (z7q 100 256) Zh.zn (Zh.zq ++ Zh.zt ++ Zh.zw) Zh.zp (z0 (z7q 100 256) Zh.zq (Zh.zt ++ Zh.zw) Zh.zs (z0 (z7q 100 256) Zh.zt (Zh.zw) Zh.zv (Zh.zy)))))
theorem z4f: (Zh.data.foldl (fun n p=>n+zg z76 z8a w76 76 6050210285 p.2) 0)=2812721249955:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w76 76 6050210285 p.2
  have h: (Zh.zh ++ Zh.zk ++ Zh.zn ++ Zh.zq ++ Zh.zt ++ Zh.zw).foldl (fun s p=>s+g p) 0 = (2123254076803+(1200842752+(48647099712+(353986304+(639228307936+36936448))))):= by
    exact (z1 g Zh.zh (Zh.zk ++ Zh.zn ++ Zh.zq ++ Zh.zt ++ Zh.zw)).trans (add_congr Zh.zi ((z1 g Zh.zk (Zh.zn ++ Zh.zq ++ Zh.zt ++ Zh.zw)).trans (add_congr Zh.zl ((z1 g Zh.zn (Zh.zq ++ Zh.zt ++ Zh.zw)).trans (add_congr Zh.zo ((z1 g Zh.zq (Zh.zt ++ Zh.zw)).trans (add_congr Zh.zr ((z1 g Zh.zt (Zh.zw)).trans (add_congr Zh.zu (Zh.zx))))))))))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z5g: Zi.data.all (z7q 73 256)=true:= by
  exact z0 (z7q 73 256) Zi.zh (Zi.zk ++ Zi.zn) Zi.zj (z0 (z7q 73 256) Zi.zk (Zi.zn) Zi.zm (Zi.zp))
theorem z4g: (Zi.data.foldl (fun n p=>n+zg z76 z8a w85 85 10461785966 p.2) 0)=2805841272397:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w85 85 10461785966 p.2
  have h: (Zi.zh ++ Zi.zk ++ Zi.zn).foldl (fun s p=>s+g p) 0 = (2487946963309+(317886961376+7347712)):= by
    exact (z1 g Zi.zh (Zi.zk ++ Zi.zn)).trans (add_congr Zi.zi ((z1 g Zi.zk (Zi.zn)).trans (add_congr Zi.zl (Zi.zo))))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z5h: Zj.data.all (z7q 52 256)=true:= by
  exact z0 (z7q 52 256) Zj.zh (Zj.zk ++ Zj.zn) Zj.zj (z0 (z7q 52 256) Zj.zk (Zj.zn) Zj.zm (Zj.zp))
theorem z4h: (Zj.data.foldl (fun n p=>n+zg z76 z8a w96 96 19304213649 p.2) 0)=2819555161783:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w96 96 19304213649 p.2
  have h: (Zj.zh ++ Zj.zk ++ Zj.zn).foldl (fun s p=>s+g p) 0 = (2717096180919+(102457193984+1786880)):= by
    exact (z1 g Zj.zh (Zj.zk ++ Zj.zn)).trans (add_congr Zj.zi ((z1 g Zj.zk (Zj.zn)).trans (add_congr Zj.zl (Zj.zo))))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z50: Z2.data.all (z7q 44 256)=true:= by
  exact z0 (z7q 44 256) Z2.zh (Z2.zk) Z2.zj (Z2.zm)
theorem z40: (Z2.data.foldl (fun n p=>n+zg z76 z8a w110 110 26476109213 p.2) 0)=2629890789618:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w110 110 26476109213 p.2
  have h: (Z2.zh ++ Z2.zk).foldl (fun s p=>s+g p) 0 = (2629683005170+207784448):= by
    exact (z1 g Z2.zh (Z2.zk)).trans (add_congr Z2.zi (Z2.zl))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z51: Z3.data.all (z7q 36 256)=true:= by
  exact z0 (z7q 36 256) Z3.zh (Z3.zk) Z3.zj (Z3.zm)
theorem z41: (Z3.data.foldl (fun n p=>n+zg z76 z8a w118 118 36855460329 p.2) 0)=2677763521357:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w118 118 36855460329 p.2
  have h: (Z3.zh ++ Z3.zk).foldl (fun s p=>s+g p) 0 = (2677590824781+172696576):= by
    exact (z1 g Z3.zh (Z3.zk)).trans (add_congr Z3.zi (Z3.zl))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z52: Z4.data.all (z7q 30 256)=true:= by
  exact z0 (z7q 30 256) Z4.zh (Z4.zk) Z4.zj (Z4.zm)
theorem z42: (Z4.data.foldl (fun n p=>n+zg z76 z8a w127 127 51835540302 p.2) 0)=2762730436617:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w127 127 51835540302 p.2
  have h: (Z4.zh ++ Z4.zk).foldl (fun s p=>s+g p) 0 = (2762583478281+146958336):= by
    exact (z1 g Z4.zh (Z4.zk)).trans (add_congr Z4.zi (Z4.zl))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z53: Z5.data.all (z7q 25 256)=true:= by
  exact z0 (z7q 25 256) Z5.zh (Z5.zk) Z5.zj (Z5.zm)
theorem z43: (Z5.data.foldl (fun n p=>n+zg z76 z8a w137 137 71172588822 p.2) 0)=2399140538540:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w137 137 71172588822 p.2
  have h: (Z5.zh ++ Z5.zk).foldl (fun s p=>s+g p) 0 = (2399014724012+125814528):= by
    exact (z1 g Z5.zh (Z5.zk)).trans (add_congr Z5.zi (Z5.zl))
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z54: Z6.data.all (z7q 21 256)=true:= by
  exact Z6.zj
theorem z44: (Z6.data.foldl (fun n p=>n+zg z76 z8a w147 147 98478552661 p.2) 0)=2526036631914:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w147 147 98478552661 p.2
  have h: (Z6.zh).foldl (fun s p=>s+g p) 0 = 2526036631914:= by
    exact Z6.zi
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z55: Z7.data.all (z7q 17 256)=true:= by
  exact Z7.zj
theorem z45: (Z7.data.foldl (fun n p=>n+zg z76 z8a w158 158 136900435710 p.2) 0)=2562895623807:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w158 158 136900435710 p.2
  have h: (Z7.zh).foldl (fun s p=>s+g p) 0 = 2562895623807:= by
    exact Z7.zi
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z56: Z8.data.all (z7q 14 256)=true:= by
  exact Z8.zj
theorem z46: (Z8.data.foldl (fun n p=>n+zg z76 z8a w170 170 186082653079 p.2) 0)=2781811157012:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w170 170 186082653079 p.2
  have h: (Z8.zh).foldl (fun s p=>s+g p) 0 = 2781811157012:= by
    exact Z8.zi
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z57: Z9.data.all (z7q 12 256)=true:= by
  exact Z9.zj
theorem z47: (Z9.data.foldl (fun n p=>n+zg z76 z8a w182 182 253828656541 p.2) 0)=2484351636574:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w182 182 253828656541 p.2
  have h: (Z9.zh).foldl (fun s p=>s+g p) 0 = 2484351636574:= by
    exact Z9.zi
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z58: Za.data.all (z7q 10 256)=true:= by
  exact Za.zj
theorem z48: (Za.data.foldl (fun n p=>n+zg z76 z8a w195 195 354300299550 p.2) 0)=2752305441020:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w195 195 354300299550 p.2
  have h: (Za.zh).foldl (fun s p=>s+g p) 0 = 2752305441020:= by
    exact Za.zi
  exact h.trans (by decide)
end Z0
namespace Z0
open Z2r Z2u
theorem z59: Zb.data.all (z7q 8 256)=true:= by
  exact Zb.zj
theorem z49: (Zb.data.foldl (fun n p=>n+zg z76 z8a w210 210 483288438055 p.2) 0)=2460349195553:= by
  let g: Nat×List Nat→Nat:= fun p=>zg z76 z8a w210 210 483288438055 p.2
  have h: (Zb.zh).foldl (fun s p=>s+g p) 0 = 2460349195553:= by
    exact Zb.zi
  exact h.trans (by decide)
end Z0
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
def z6: ℕ→List ℕ
| 0=>Z1c.bad0
| 1=>Z1c.bad1
| 2=>Z1c.bad2
| 3=>Z1c.bad3
| 4=>Z1c.bad4
| 5=>Z1c.bad5
| 6=>Z1c.bad6
| 7=>Z1c.bad7
| _=>[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000 in
lemma z69: global z6=z63:= by decide +kernel
lemma zd (i:ℕ) (hi:i<8): ∀ j∈z6 i,j<4096:= by
  interval_cases i
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1z j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z20 j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z21 j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z22 j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z23 j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z24 j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z25 j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z26 j hj)
lemma z70 (i:ℕ) (hi:i<8): (z6 i).Nodup:= by
  interval_cases i
  · exact z3b
  · exact z3c
  · exact z3d
  · exact z3e
  · exact z3f
  · exact z3g
  · exact z3h
  · exact z3i
lemma z6t (i:ℕ) (hi:i<8): z2 z76 z8a w64 12 (4096*i) 256 160 32 803851250=z73 (z6 i):= by
  interval_cases i
  · exact Z1c.z6j
  · exact Z1c.z6k
  · exact Z1c.z6o
  · exact Z1c.z6p
  · exact Z1c.z6q
  · exact Z1c.z6r
  · exact Z1c.z6s
  · exact Z1c.z6u
lemma z6f (M:ℝ) (K cut:ℕ) (hM:64≤ M) (hM':M≤ 70) (hK:4*M≤(K:ℝ))
    (j:ℕ) (hj:j<32768) (hgood:j∉z63) (hcut:cut≤(j+1)*256)
    (x:ℝ) (hx:x∈Icc (Zl.pts cut j) (Zl.pts cut (j+1))):
    Z2l.scaled M K x≤(13107:ℝ)/R:= by
  have hM0:0<M:=by linarith
  have hNorm:= (z74 70 548314 2525376858 162 M hM0 hM' param68).1
  have hK160:160≤ K:= by exact_mod_cast (show (160:ℝ)≤ K by linarith)
  have hWfit: ∀ k<160,get 32 w64 k≤ Q:= by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp z82 k (List.mem_range.mpr (by omega)))
  rw [←z69] at hgood
  exact z6i 64 w64 2525376858 803851250 13107 cut z6 (by decide) (by decide) (by decide) (by decide)
    hWfit zd z70 z6t Z1c.bulk_check
    M K hM hK160 hNorm w64_check j hj hgood hcut x hx
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7h (M:ℝ) (K:ℕ) (hM:64≤ M) (hM':M≤ 65) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 65 528369 1809236986 195 M hM0 hM' param64
  apply z3z M K 195 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*64≤ K:= by exact_mod_cast (show (4*64:ℝ)≤ K by linarith)
  apply z9 M K 64 w64 195 1809236986 13107 cost64 z63 Zc.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w64_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound64 j hj)
  · exact nodup64
  · exact z4s
  · intro p hp
    exact List.all_eq_true.mp z5a p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5s p hp)
  · exact z4a
  · intro j hj hn hEnd x hx
    exact z6f M K 195 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Zc.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7i (M:ℝ) (K:ℕ) (hM:65≤ M) (hM':M≤ 66) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 66 532417 1937904440 188 M hM0 hM' param65
  apply z3z M K 188 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*65≤ K:= by exact_mod_cast (show (4*65:ℝ)≤ K by linarith)
  apply z9 M K 65 w65 188 1937904440 13107 cost65 z63 Zd.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w65_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound64 j hj)
  · exact nodup64
  · exact z4t
  · intro p hp
    exact List.all_eq_true.mp z5b p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5t p hp)
  · exact z4b
  · intro j hj hn hEnd x hx
    exact z6f M K 188 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Zd.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7j (M:ℝ) (K:ℕ) (hM:66≤ M) (hM':M≤ 68) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 68 540424 2216536973 174 M hM0 hM' param66
  apply z3z M K 174 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*66≤ K:= by exact_mod_cast (show (4*66:ℝ)≤ K by linarith)
  apply z9 M K 66 w66 174 2216536973 13107 cost66 z63 Ze.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w66_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound64 j hj)
  · exact nodup64
  · exact z4u
  · intro p hp
    exact List.all_eq_true.mp z5c p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5u p hp)
  · exact z4c
  · intro j hj hn hEnd x hx
    exact z6f M K 174 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Ze.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7k (M:ℝ) (K:ℕ) (hM:68≤ M) (hM':M≤ 70) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 70 548314 2525376858 162 M hM0 hM' param68
  apply z3z M K 162 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*68≤ K:= by exact_mod_cast (show (4*68:ℝ)≤ K by linarith)
  apply z9 M K 68 w68 162 2525376858 13107 cost68 z63 Zf.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w68_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound64 j hj)
  · exact nodup64
  · exact z4v
  · intro p hp
    exact List.all_eq_true.mp z5d p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5v p hp)
  · exact z4d
  · intro j hj hn hEnd x hx
    exact z6f M K 162 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Zf.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
def z7: ℕ→List ℕ
| 0=>Z1d.bad0
| 1=>Z1d.bad1
| 2=>Z1d.bad2
| 3=>Z1d.bad3
| 4=>Z1d.bad4
| 5=>Z1d.bad5
| 6=>Z1d.bad6
| 7=>Z1d.bad7
| _=>[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000 in
lemma z6a: global z7=z64:= by decide +kernel
lemma ze (i:ℕ) (hi:i<8): ∀ j∈z7 i,j<4096:= by
  interval_cases i
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z27 j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z28 j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z29 j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2a j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2b j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2c j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2d j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2e j hj)
lemma z71 (i:ℕ) (hi:i<8): (z7 i).Nodup:= by
  interval_cases i
  · exact z3j
  · exact z3k
  · exact z3l
  · exact z3m
  · exact z3n
  · exact z3o
  · exact z3p
  · exact z3q
lemma z6v (i:ℕ) (hi:i<8): z2 z76 z8a w70 12 (4096*i) 256 160 32 833178761=z73 (z7 i):= by
  interval_cases i
  · exact Z1d.z6j
  · exact Z1d.z6k
  · exact Z1d.z6o
  · exact Z1d.z6p
  · exact Z1d.z6q
  · exact Z1d.z6r
  · exact Z1d.z6s
  · exact Z1d.z6u
lemma z6g (M:ℝ) (K cut:ℕ) (hM:70≤ M) (hM':M≤ 85) (hK:4*M≤(K:ℝ))
    (j:ℕ) (hj:j<32768) (hgood:j∉z64) (hcut:cut≤(j+1)*256)
    (x:ℝ) (hx:x∈Icc (Zl.pts cut j) (Zl.pts cut (j+1))):
    Z2l.scaled M K x≤(13107:ℝ)/R:= by
  have hM0:0<M:=by linarith
  have hNorm:= (z74 85 604213 6050210285 100 M hM0 hM' param76).1
  have hK160:160≤ K:= by exact_mod_cast (show (160:ℝ)≤ K by linarith)
  have hWfit: ∀ k<160,get 32 w70 k≤ Q:= by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp z86 k (List.mem_range.mpr (by omega)))
  rw [←z6a] at hgood
  exact z6i 70 w70 6050210285 833178761 13107 cut z7 (by decide) (by decide) (by decide) (by decide)
    hWfit ze z71 z6v Z1d.bulk_check
    M K hM hK160 hNorm w70_check j hj hgood hcut x hx
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7l (M:ℝ) (K:ℕ) (hM:70≤ M) (hM':M≤ 76) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 76 571330 3656336010 132 M hM0 hM' param70
  apply z3z M K 132 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*70≤ K:= by exact_mod_cast (show (4*70:ℝ)≤ K by linarith)
  apply z9 M K 70 w70 132 3656336010 13107 cost70 z64 Zg.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w70_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound70 j hj)
  · exact nodup70
  · exact z4w
  · intro p hp
    exact List.all_eq_true.mp z5e p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5w p hp)
  · exact z4e
  · intro j hj hn hEnd x hx
    exact z6g M K 132 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Zg.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7m (M:ℝ) (K:ℕ) (hM:76≤ M) (hM':M≤ 85) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 85 604213 6050210285 100 M hM0 hM' param76
  apply z3z M K 100 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*76≤ K:= by exact_mod_cast (show (4*76:ℝ)≤ K by linarith)
  apply z9 M K 76 w76 100 6050210285 13107 cost76 z64 Zh.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w76_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound70 j hj)
  · exact nodup70
  · exact z4x
  · intro p hp
    exact List.all_eq_true.mp z5f p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5x p hp)
  · exact z4f
  · intro j hj hn hEnd x hx
    exact z6g M K 100 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Zh.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
def z8: ℕ→List ℕ
| 0=>Z1e.bad0
| 1=>Z1e.bad1
| 2=>Z1e.bad2
| 3=>Z1e.bad3
| 4=>Z1e.bad4
| 5=>Z1e.bad5
| 6=>Z1e.bad6
| 7=>Z1e.bad7
| _=>[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000 in
lemma z6b: global z8=z65:= by decide +kernel
lemma zf (i:ℕ) (hi:i<8): ∀ j∈z8 i,j<4096:= by
  interval_cases i
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2f j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2g j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2h j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2i j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2j j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2k j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2l j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z2m j hj)
lemma z72 (i:ℕ) (hi:i<8): (z8 i).Nodup:= by
  interval_cases i
  · exact z3r
  · exact z3s
  · exact z3t
  · exact z3u
  · exact z3v
  · exact z3w
  · exact z3x
  · exact z3y
lemma z6w (i:ℕ) (hi:i<8): z2 z76 z8a w85 12 (4096*i) 256 160 32 872124727=z73 (z8 i):= by
  interval_cases i
  · exact Z1e.z6j
  · exact Z1e.z6k
  · exact Z1e.z6o
  · exact Z1e.z6p
  · exact Z1e.z6q
  · exact Z1e.z6r
  · exact Z1e.z6s
  · exact Z1e.z6u
lemma z6h (M:ℝ) (K cut:ℕ) (hM:85≤ M) (hM':M≤ 110) (hK:4*M≤(K:ℝ))
    (j:ℕ) (hj:j<32768) (hgood:j∉z65) (hcut:cut≤(j+1)*256)
    (x:ℝ) (hx:x∈Icc (Zl.pts cut j) (Zl.pts cut (j+1))):
    Z2l.scaled M K x≤(13107:ℝ)/R:= by
  have hM0:0<M:=by linarith
  have hNorm:= (z74 110 687348 19304213649 52 M hM0 hM' param96).1
  have hK160:160≤ K:= by exact_mod_cast (show (160:ℝ)≤ K by linarith)
  have hWfit: ∀ k<160,get 32 w85 k≤ Q:= by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp z88 k (List.mem_range.mpr (by omega)))
  rw [←z6b] at hgood
  exact z6i 85 w85 19304213649 872124727 13107 cut z8 (by decide) (by decide) (by decide) (by decide)
    hWfit zf z72 z6w Z1e.bulk_check
    M K hM hK160 hNorm w85_check j hj hgood hcut x hx
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7n (M:ℝ) (K:ℕ) (hM:85≤ M) (hM':M≤ 96) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 96 642120 10461785966 73 M hM0 hM' param85
  apply z3z M K 73 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*85≤ K:= by exact_mod_cast (show (4*85:ℝ)≤ K by linarith)
  apply z9 M K 85 w85 73 10461785966 13107 cost85 z65 Zi.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w85_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound85 j hj)
  · exact nodup85
  · exact z4y
  · intro p hp
    exact List.all_eq_true.mp z5g p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5y p hp)
  · exact z4g
  · intro j hj hn hEnd x hx
    exact z6h M K 73 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Zi.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7o (M:ℝ) (K:ℕ) (hM:96≤ M) (hM':M≤ 110) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 110 687348 19304213649 52 M hM0 hM' param96
  apply z3z M K 52 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*96≤ K:= by exact_mod_cast (show (4*96:ℝ)≤ K by linarith)
  apply z9 M K 96 w96 52 19304213649 13107 cost96 z65 Zj.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w96_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound85 j hj)
  · exact nodup85
  · exact z4z
  · intro p hp
    exact List.all_eq_true.mp z5h p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5z p hp)
  · exact z4h
  · intro j hj hn hEnd x hx
    exact z6h M K 52 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Zj.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
def z3: ℕ→List ℕ
| 0=>Z19.bad0
| 1=>Z19.bad1
| 2=>Z19.bad2
| 3=>Z19.bad3
| 4=>Z19.bad4
| 5=>Z19.bad5
| 6=>Z19.bad6
| 7=>Z19.bad7
| _=>[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000 in
lemma z66: global z3=z60:= by decide +kernel
lemma za (i:ℕ) (hi:i<8): ∀ j∈z3 i,j<4096:= by
  interval_cases i
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1b j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1c j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1d j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1e j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1f j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1g j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1h j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1i j hj)
lemma z6x (i:ℕ) (hi:i<8): (z3 i).Nodup:= by
  interval_cases i
  · exact z2n
  · exact z2o
  · exact z2p
  · exact z2q
  · exact z2r
  · exact z2s
  · exact z2t
  · exact z2u
lemma z6l (i:ℕ) (hi:i<8): z2 z76 z8a w110 12 (4096*i) 256 160 32 915923829=z73 (z3 i):= by
  interval_cases i
  · exact Z19.z6j
  · exact Z19.z6k
  · exact Z19.z6o
  · exact Z19.z6p
  · exact Z19.z6q
  · exact Z19.z6r
  · exact Z19.z6s
  · exact Z19.z6u
lemma z6c (M:ℝ) (K cut:ℕ) (hM:110≤ M) (hM':M≤ 147) (hK:4*M≤(K:ℝ))
    (j:ℕ) (hj:j<32768) (hgood:j∉z60) (hcut:cut≤(j+1)*256)
    (x:ℝ) (hx:x∈Icc (Zl.pts cut j) (Zl.pts cut (j+1))):
    Z2l.scaled M K x≤(13107:ℝ)/R:= by
  have hM0:0<M:=by linarith
  have hNorm:= (z74 147 794582 71172588822 25 M hM0 hM' param137).1
  have hK160:160≤ K:= by exact_mod_cast (show (160:ℝ)≤ K by linarith)
  have hWfit: ∀ k<160,get 32 w110 k≤ Q:= by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp z7s k (List.mem_range.mpr (by omega)))
  rw [←z66] at hgood
  exact z6i 110 w110 71172588822 915923829 13107 cut z3 (by decide) (by decide) (by decide) (by decide)
    hWfit za z6x z6l Z19.bulk_check
    M K hM hK160 hNorm w110_check j hj hgood hcut x hx
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z77 (M:ℝ) (K:ℕ) (hM:110≤ M) (hM':M≤ 118) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 118 711904 26476109213 44 M hM0 hM' param110
  apply z3z M K 44 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*110≤ K:= by exact_mod_cast (show (4*110:ℝ)≤ K by linarith)
  apply z9 M K 110 w110 44 26476109213 13107 cost110 z60 Z2.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w110_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound110 j hj)
  · exact nodup110
  · exact z4i
  · intro p hp
    exact List.all_eq_true.mp z50 p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5i p hp)
  · exact z40
  · intro j hj hn hEnd x hx
    exact z6c M K 44 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Z2.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z78 (M:ℝ) (K:ℕ) (hM:118≤ M) (hM':M≤ 127) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 127 738554 36855460329 36 M hM0 hM' param118
  apply z3z M K 36 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*118≤ K:= by exact_mod_cast (show (4*118:ℝ)≤ K by linarith)
  apply z9 M K 118 w118 36 36855460329 13107 cost118 z60 Z3.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w118_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound110 j hj)
  · exact nodup110
  · exact z4j
  · intro p hp
    exact List.all_eq_true.mp z51 p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5j p hp)
  · exact z41
  · intro j hj hn hEnd x hx
    exact z6c M K 36 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Z3.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z79 (M:ℝ) (K:ℕ) (hM:127≤ M) (hM':M≤ 137) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 137 767080 51835540302 30 M hM0 hM' param127
  apply z3z M K 30 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*127≤ K:= by exact_mod_cast (show (4*127:ℝ)≤ K by linarith)
  apply z9 M K 127 w127 30 51835540302 13107 cost127 z60 Z4.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w127_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound110 j hj)
  · exact nodup110
  · exact z4k
  · intro p hp
    exact List.all_eq_true.mp z52 p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5k p hp)
  · exact z42
  · intro j hj hn hEnd x hx
    exact z6c M K 30 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Z4.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7a (M:ℝ) (K:ℕ) (hM:137≤ M) (hM':M≤ 147) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 147 794582 71172588822 25 M hM0 hM' param137
  apply z3z M K 25 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*137≤ K:= by exact_mod_cast (show (4*137:ℝ)≤ K by linarith)
  apply z9 M K 137 w137 25 71172588822 13107 cost137 z60 Z5.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w137_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound110 j hj)
  · exact nodup110
  · exact z4l
  · intro p hp
    exact List.all_eq_true.mp z53 p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5l p hp)
  · exact z43
  · intro j hj hn hEnd x hx
    exact z6c M K 25 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Z5.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
def z4: ℕ→List ℕ
| 0=>Z1a.bad0
| 1=>Z1a.bad1
| 2=>Z1a.bad2
| 3=>Z1a.bad3
| 4=>Z1a.bad4
| 5=>Z1a.bad5
| 6=>Z1a.bad6
| 7=>Z1a.bad7
| _=>[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000 in
lemma z67: global z4=z61:= by decide +kernel
lemma zb (i:ℕ) (hi:i<8): ∀ j∈z4 i,j<4096:= by
  interval_cases i
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1j j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1k j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1l j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1m j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1n j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1o j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1p j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1q j hj)
lemma z6y (i:ℕ) (hi:i<8): (z4 i).Nodup:= by
  interval_cases i
  · exact z2v
  · exact z2w
  · exact z2x
  · exact z2y
  · exact z2z
  · exact z30
  · exact z31
  · exact z32
lemma z6m (i:ℕ) (hi:i<8): z2 z76 z8a w147 12 (4096*i) 256 160 32 948186107=z73 (z4 i):= by
  interval_cases i
  · exact Z1a.z6j
  · exact Z1a.z6k
  · exact Z1a.z6o
  · exact Z1a.z6p
  · exact Z1a.z6q
  · exact Z1a.z6r
  · exact Z1a.z6s
  · exact Z1a.z6u
lemma z6d (M:ℝ) (K cut:ℕ) (hM:147≤ M) (hM':M≤ 182) (hK:4*M≤(K:ℝ))
    (j:ℕ) (hj:j<32768) (hgood:j∉z61) (hcut:cut≤(j+1)*256)
    (x:ℝ) (hx:x∈Icc (Zl.pts cut j) (Zl.pts cut (j+1))):
    Z2l.scaled M K x≤(13107:ℝ)/R:= by
  have hM0:0<M:=by linarith
  have hNorm:= (z74 182 884129 186082653079 14 M hM0 hM' param170).1
  have hK160:160≤ K:= by exact_mod_cast (show (160:ℝ)≤ K by linarith)
  have hWfit: ∀ k<160,get 32 w147 k≤ Q:= by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp z7w k (List.mem_range.mpr (by omega)))
  rw [←z67] at hgood
  exact z6i 147 w147 186082653079 948186107 13107 cut z4 (by decide) (by decide) (by decide) (by decide)
    hWfit zb z6y z6m Z1a.bulk_check
    M K hM hK160 hNorm w147_check j hj hgood hcut x hx
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7b (M:ℝ) (K:ℕ) (hM:147≤ M) (hM':M≤ 158) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 158 823775 98478552661 21 M hM0 hM' param147
  apply z3z M K 21 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*147≤ K:= by exact_mod_cast (show (4*147:ℝ)≤ K by linarith)
  apply z9 M K 147 w147 21 98478552661 13107 cost147 z61 Z6.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w147_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound147 j hj)
  · exact nodup147
  · exact z4m
  · intro p hp
    exact List.all_eq_true.mp z54 p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5m p hp)
  · exact z44
  · intro j hj hn hEnd x hx
    exact z6d M K 21 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Z6.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7c (M:ℝ) (K:ℕ) (hM:158≤ M) (hM':M≤ 170) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 170 854485 136900435710 17 M hM0 hM' param158
  apply z3z M K 17 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*158≤ K:= by exact_mod_cast (show (4*158:ℝ)≤ K by linarith)
  apply z9 M K 158 w158 17 136900435710 13107 cost158 z61 Z7.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w158_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound147 j hj)
  · exact nodup147
  · exact z4n
  · intro p hp
    exact List.all_eq_true.mp z55 p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5n p hp)
  · exact z45
  · intro j hj hn hEnd x hx
    exact z6d M K 17 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Z7.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7d (M:ℝ) (K:ℕ) (hM:170≤ M) (hM':M≤ 182) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 182 884129 186082653079 14 M hM0 hM' param170
  apply z3z M K 14 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*170≤ K:= by exact_mod_cast (show (4*170:ℝ)≤ K by linarith)
  apply z9 M K 170 w170 14 186082653079 13107 cost170 z61 Z8.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w170_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound147 j hj)
  · exact nodup147
  · exact z4o
  · intro p hp
    exact List.all_eq_true.mp z56 p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5o p hp)
  · exact z46
  · intro j hj hn hEnd x hx
    exact z6d M K 14 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Z8.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
def z5: ℕ→List ℕ
| 0=>Z1b.bad0
| 1=>Z1b.bad1
| 2=>Z1b.bad2
| 3=>Z1b.bad3
| 4=>Z1b.bad4
| 5=>Z1b.bad5
| 6=>Z1b.bad6
| 7=>Z1b.bad7
| _=>[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000 in
lemma z68: global z5=z62:= by decide +kernel
lemma zc (i:ℕ) (hi:i<8): ∀ j∈z5 i,j<4096:= by
  interval_cases i
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1r j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1s j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1t j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1u j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1v j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1w j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1x j hj)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp z1y j hj)
lemma z6z (i:ℕ) (hi:i<8): (z5 i).Nodup:= by
  interval_cases i
  · exact z33
  · exact z34
  · exact z35
  · exact z36
  · exact z37
  · exact z38
  · exact z39
  · exact z3a
lemma z6n (i:ℕ) (hi:i<8): z2 z76 z8a w182 12 (4096*i) 256 160 32 980225248=z73 (z5 i):= by
  interval_cases i
  · exact Z1b.z6j
  · exact Z1b.z6k
  · exact Z1b.z6o
  · exact Z1b.z6p
  · exact Z1b.z6q
  · exact Z1b.z6r
  · exact Z1b.z6s
  · exact Z1b.z6u
lemma z6e (M:ℝ) (K cut:ℕ) (hM:182≤ M) (hM':M≤ 225) (hK:4*M≤(K:ℝ))
    (j:ℕ) (hj:j<32768) (hgood:j∉z62) (hcut:cut≤(j+1)*256)
    (x:ℝ) (hx:x∈Icc (Zl.pts cut j) (Zl.pts cut (j+1))):
    Z2l.scaled M K x≤(13107:ℝ)/R:= by
  have hM0:0<M:=by linarith
  have hNorm:= (z74 225 983041 483288438055 8 M hM0 hM' param210).1
  have hK160:160≤ K:= by exact_mod_cast (show (160:ℝ)≤ K by linarith)
  have hWfit: ∀ k<160,get 32 w182 k≤ Q:= by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp z7z k (List.mem_range.mpr (by omega)))
  rw [←z68] at hgood
  exact z6i 182 w182 483288438055 980225248 13107 cut z5 (by decide) (by decide) (by decide) (by decide)
    hWfit zc z6z z6n Z1b.bulk_check
    M K hM hK160 hNorm w182_check j hj hgood hcut x hx
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7e (M:ℝ) (K:ℕ) (hM:182≤ M) (hM':M≤ 195) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 195 915161 253828656541 12 M hM0 hM' param182
  apply z3z M K 12 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*182≤ K:= by exact_mod_cast (show (4*182:ℝ)≤ K by linarith)
  apply z9 M K 182 w182 12 253828656541 13107 cost182 z62 Z9.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w182_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound182 j hj)
  · exact nodup182
  · exact z4p
  · intro p hp
    exact List.all_eq_true.mp z57 p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5p p hp)
  · exact z47
  · intro j hj hn hEnd x hx
    exact z6e M K 12 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Z9.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7f (M:ℝ) (K:ℕ) (hM:195≤ M) (hM':M≤ 210) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 210 949707 354300299550 10 M hM0 hM' param195
  apply z3z M K 10 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*195≤ K:= by exact_mod_cast (show (4*195:ℝ)≤ K by linarith)
  apply z9 M K 195 w195 10 354300299550 13107 cost195 z62 Za.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w195_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound182 j hj)
  · exact nodup182
  · exact z4q
  · intro p hp
    exact List.all_eq_true.mp z58 p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5q p hp)
  · exact z48
  · intro j hj hn hEnd x hx
    exact z6e M K 10 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Za.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
lemma z7g (M:ℝ) (K:ℕ) (hM:210≤ M) (hM':M≤ 225) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  have hM0:0<M:=by linarith
  have hP:=z74 225 983041 483288438055 8 M hM0 hM' param210
  apply z3z M K 8 (by linarith) (by simpa [sc,mul_assoc] using hP.2)
  have hKa: 4*210≤ K:= by exact_mod_cast (show (4*210:ℝ)≤ K by linarith)
  apply z9 M K 210 w210 8 483288438055 13107 cost210 z62 Zb.data
    (by linarith) (by decide) hM hKa (by decide) hP.1 w210_check
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp bound182 j hj)
  · exact nodup182
  · exact z4r
  · intro p hp
    exact List.all_eq_true.mp z59 p hp
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp z5r p hp)
  · exact z49
  · intro j hj hn hEnd x hx
    exact z6e M K 8 (by linarith) (by linarith) hK j hj hn hEnd x hx
  · exact Zb.z7p
end
end Z2o
namespace Z2o
open Real Finset Set MeasureTheory Z2r Z2u Z2t Z2d Z0 Z2q Z1k Z2s Z1t Z2a
open scoped Interval
noncomputable section
set_option maxHeartbeats 500000 in
lemma small_tail (M:ℝ) (K:ℕ) (hM:64≤ M) (hM':M≤ 225) (hK:4*M≤(K:ℝ)):
    (M^2*sc M)*(∫ θ in 2.5/sc M..Real.pi,‖G M K θ‖)≤ 1.335:= by
  by_cases h65:M≤ 65
  · exact z7h M K (by linarith) h65 hK
  by_cases h66:M≤ 66
  · exact z7i M K (by linarith) h66 hK
  by_cases h68:M≤ 68
  · exact z7j M K (by linarith) h68 hK
  by_cases h70:M≤ 70
  · exact z7k M K (by linarith) h70 hK
  by_cases h76:M≤ 76
  · exact z7l M K (by linarith) h76 hK
  by_cases h85:M≤ 85
  · exact z7m M K (by linarith) h85 hK
  by_cases h96:M≤ 96
  · exact z7n M K (by linarith) h96 hK
  by_cases h110:M≤ 110
  · exact z7o M K (by linarith) h110 hK
  by_cases h118:M≤ 118
  · exact z77 M K (by linarith) h118 hK
  by_cases h127:M≤ 127
  · exact z78 M K (by linarith) h127 hK
  by_cases h137:M≤ 137
  · exact z79 M K (by linarith) h137 hK
  by_cases h147:M≤ 147
  · exact z7a M K (by linarith) h147 hK
  by_cases h158:M≤ 158
  · exact z7b M K (by linarith) h158 hK
  by_cases h170:M≤ 170
  · exact z7c M K (by linarith) h170 hK
  by_cases h182:M≤ 182
  · exact z7d M K (by linarith) h182 hK
  by_cases h195:M≤ 195
  · exact z7e M K (by linarith) h195 hK
  by_cases h210:M≤ 210
  · exact z7f M K (by linarith) h210 hK
  exact z7g M K (by linarith) hM' hK
end
end Z2o
namespace Zm
open Real Complex MeasureTheory Z1 Z2a Z2j
open scoped Interval
noncomputable section
lemma positive (M:ℝ) (K:ℕ) (hM:64≤ M) (hK:4*M≤(K:ℝ)):
    0<∫ θ in 0..Real.pi,(G M K θ).re:= by
  by_cases h:M≤ 225
  · exact Z2e.positive_small M K hM (Z2o.small_tail M K hM h hK)
  · exact Z2e.positive_large M K (by linarith) (Z1p.tail M K (by linarith) hK)
theorem root:
    (∀ n:ℕ,N₀<n → a Z17.r n = -1 ∨ 37163 ≤ a Z17.r n) ∧
    (∀ m:ℕ,37163≤ m → ∃ n:ℕ,N₀<n ∧ a Z17.r n=m) ∧
    (∀ n n':ℕ,N₀<n → n<n' → a Z17.r n≠-1 → a Z17.r n'≠-1 → a Z17.r n<a Z17.r n'):=
  Z2i.root_from_positive Z2k.large_saddle positive
end
end Zm
theorem OMA.solution: type_of% @OMA.S_oeis_a097563.main:= by
  exact Zm.root
