module
public import CslibFrontier.Computability.Communication.NOF.Cube
public import CslibFrontier.Computability.DecisionTree.Fourier
public import CslibFrontier.Foundations.Algebra.FiniteMagnitude
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
public import CslibFrontier.Foundations.BooleanAnalysis.Concentration
public import CslibFrontier.Foundations.Data.BitString.AgreeExpect
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.WeightInterval
public import CslibFrontier.Foundations.Data.Finset.ExpectPi
public import CslibFrontier.Foundations.Data.Finset.ExpectResample
public import CslibFrontier.Foundations.Data.List.Blocks
public import CslibFrontier.Foundations.Probability.CoordinateExpectation
public import CslibFrontier.Foundations.Probability.EfronStein
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.FinEnum
public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import PaperLib.Combinatorics.SetFamily.PoissonChernoff
public import PaperLib.Computability.Circuit.LayeredBranchingProgram
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import PaperLib.Computability.QueryComplexity.CellProbe
public import PaperLib.Computability.QueryComplexity.PromiseAdversary
public import PaperLib.Data.Finset.LexRanking
public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.Probability.Concentration.BernoulliBernstein

@[expose] public section

/-! The test for a systematic binary generator. It uses only the Lean
    prelude. All bit positions are numbered from the low end. -/
namespace Challenge

abbrev Blocks (n : Nat) := (BitVec n × BitVec n) × (BitVec n × BitVec n)
abbrev Address (n : Nat) := (Bool × Bool) × Fin n

def lookup {n} (x : Blocks n) (a : Address n) : Bool :=
  let pair := if a.1.1 then x.2 else x.1
  let word := if a.1.2 then pair.2 else pair.1
  word.getLsbD a.2.val

/-- Arbitrary layered binary branching programs, width at most 2^s.
    Addresses and transitions can depend on both layer and state. -/
structure Program (n s : Nat) where
  start : BitVec s
  query : Nat → BitVec s → Address n
  next : Nat → BitVec s → Bool → BitVec s
  accept : BitVec s → Bool

def run {n s} (P : Program n s) (x : Blocks n) : Nat → BitVec s
  | 0 => P.start
  | j+1 =>
    let q := run P x j
    P.next j q (lookup x (P.query j q))

def parity (a : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => parity a i ^^ a i

def product (a b : Nat → Bool) (j : Nat) : Bool :=
  parity (fun i => a i && b (j-i)) (j+1)

/-- The ith new bit is the inner product of z with T^i times the
    ordinary binary polynomial product of the four data words. -/
def extend {n} (b : Nat) (x : Blocks n) (z : BitVec (5*n)) : BitVec b :=
  let h := product (product (product x.1.1.getLsbD x.1.2.getLsbD)
    x.2.1.getLsbD) x.2.2.getLsbD
  let atBit := fun i : Fin b =>
    let coeff := product h (fun k => decide (k = i.val))
    parity (fun j => coeff j && z.getLsbD j) (5*n)
  (BitVec.ofBoolListLE (List.ofFn atBit)).setWidth b

def allBits (m : Nat) := (List.finRange (2^m)).map (@BitVec.ofFin m)

def cross {α β : Type} (a : List α) (b : List β) :=
  a.flatMap (fun x => b.map (fun y => (x,y)))

def inputs (n : Nat) :=
  let p := cross (allBits n) (allBits n)
  cross (cross p p) (allBits (5*n))

/-- The distinguishing advantage is the absolute value of this
    integer divided by 2^(9*n + pad + b). The program may depend
    arbitrarily on the unused seed bits, on z and on the candidate
    suffix. Only probes to the four data words are charged. -/
def difference {n pad b s : Nat} (time : Nat)
    (P : BitVec pad → BitVec (5*n) → BitVec b → Program n s) : Int :=
  let test := fun r (w : Blocks n × BitVec (5*n)) v =>
    let p := P r w.2 v
    if p.accept (run p w.1 time) then (1 : Int) else 0
  ((allBits pad).map fun r =>
    2^b * ((inputs n).map fun w => test r w (extend b w.1 w.2)).sum -
    ((inputs n).map fun w => ((allBits b).map (test r w)).sum).sum).sum

/-- For every linear probe budget there is a positive stretch
    fraction 1/C. At every sufficiently large seed length m, we
    append floor(m/C) bits. A width of 2^(floor(m/C)+1) is allowed. -/
def BinaryStretch : Prop :=
  ∀ K : Nat, 0 < K → ∃ C m₀ : Nat, 2 ≤ C ∧ C ≤ m₀ ∧
    ∀ m : Nat, m₀ ≤ m →
      let n := 2 ^ (m / 9).log2
      let pad := m - 9*n
      let b := m / C
      9*n ≤ m ∧ 0 < b ∧ b ≤ n ∧
      ∀ P : BitVec pad → BitVec (5*n) → BitVec b → Program n (b+1),
        2^(2*(b+1)) * (difference (K*m) P).natAbs ≤ 2^(m+b)

end Challenge

section
/-! Independent formulation with the decision branching programs in PaperLib.
At each layer the width may vary. The test may finish early. The proposed
suffix, unused bits and last five words are supplied without charge. -/
open Challenge PaperLib
namespace Standard
abbrev Test (n : ℕ) := DecisionBranchingProgram (Address n) Bool
abbrev Input (n : ℕ) := Blocks n × BitVec (5*n)
abbrev Family (n p b : ℕ) := BitVec p → BitVec (5*n) → BitVec b → Test n
variable {n p b : ℕ}

def within (P : Family n p b) (s T : ℕ) : Prop :=
  ∀ r z v, (P r z v).HasTimeSpace s T

def tally (P : Family n p b) : ℤ :=
  let a := fun r (w : Input n) v =>
    if (P r w.2 v).eval (lookup w.1) then (1 : ℤ) else 0
  ∑ r, ((2:ℤ)^b * (∑ w : Input n, a r w (extend b w.1 w.2)) -
    ∑ w : Input n, ∑ v, a r w v)

def PaperStretch : Prop :=
  ∀ K : ℕ, 0 < K → ∃ C m₀ : ℕ, 2 ≤ C ∧ C ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m →
      let n := 2 ^ (m / 9).log2
      let p := m - 9*n
      let b := m / C
      9*n ≤ m ∧ 0 < b ∧ b ≤ n ∧
      ∀ P : Family n p b, within P (b+1) (K*m) →
        2^(2*(b+1)) * (tally P).natAbs ≤ 2^(m+b)

end Standard
end

open ProbabilityTheory Finset

noncomputable section
open scoped BigOperators

namespace Standard
open Challenge Cslib.BitString CommunicationComplexity Finset Function
variable {n p b s T : ℕ}

/-! The frozen challenge and the formulation using PaperLib sum over
exactly the same tests. Here we embed a fixed-width reader into PaperLib. -/

theorem bits (m : ℕ) (f : BitVec m → ℤ) : ((allBits m).map f).sum = ∑ x, f x := by
  rw [allBits,List.map_map,← List.ofFn_eq_map,List.sum_ofFn]
  exact Fintype.sum_equiv (FinEnum.equiv (α := BitVec m)).symm _ _ (fun _ => rfl)

abbrev fixed (P : Program n s) (T : ℕ) : Test n where
  time := T
  width _ := 2^s
  start := P.start.toFin
  query j u := P.query j (BitVec.ofFin u)
  step j u a := (P.next j (BitVec.ofFin u) a).toFin
  output u := P.accept (BitVec.ofFin u)

theorem fixed_eval (P : Program n s) (T : ℕ) (x : Blocks n) :
    (fixed P T).eval (lookup x) = P.accept (run P x T) := by
  have h (j : Fin (T+1)) : (fixed P T).stateAt (lookup x) j =
      (run P x j.val).toFin := by
    induction j using Fin.induction with
    | zero => rw [PaperLib.TerminalBranchingProgram.stateAt_zero]; rfl
    | succ j ih =>
      rw [PaperLib.TerminalBranchingProgram.stateAt_succ, ih]
      rfl
  exact congrArg (fixed P T).output (h (Fin.last T))

theorem tallies (T : ℕ)
    (Q : BitVec p → BitVec (5*n) → BitVec b → Program n s) (P : Family n p b)
    (e : ∀ r z v x, (P r z v).eval (lookup x) =
      (Q r z v).accept (run (Q r z v) x T)) :
    difference T Q = tally P := by
  simp only [difference,tally,inputs,cross,List.sum_map_flatMap,List.map_map,bits,
    Function.comp_apply,Fintype.sum_prod_type,e]

theorem original_test (proof : PaperStretch) : BinaryStretch := by
  intro K pos
  obtain ⟨C, m₀, hC, hm, H⟩ := proof K pos
  refine ⟨C, m₀, hC, hm, fun m e => ?_⟩
  obtain ⟨l,bp,bn,h⟩ := H m e
  refine ⟨l,bp,bn,fun Q => ?_⟩
  let P := fun r z v => fixed (Q r z v) (K*m)
  rw [tallies _ Q P (fun _ _ _ => fixed_eval _ _)]
  exact h P fun _ _ _ =>
    (PaperLib.TerminalBranchingProgram.hasTimeSpace_iff _).mpr ⟨le_rfl,fun _ => le_rfl⟩

/-! Embed every bounded PaperLib test in the fixed-bit challenge, including
varying widths, layer-dependent transitions, early stopping and time zero. -/
variable (M : Test n) (pos : 0 < n) (w : ∀ j, M.width j ≤ 2^s)

def simulate : Program n s where
  start := BitVec.ofFin (M.start.castLE (w 0))
  query t u := let d : Address n := ((false,false),⟨0,pos⟩)
               if h : t < M.time then M.queryUniform _ d ⟨t,h⟩ u.toFin else d
  next t u a := if h : t < M.time then
    BitVec.ofFin (M.stepUniform _ w ⟨t,h⟩ u.toFin a) else u
  accept u := M.outputUniform _ false u.toFin

theorem simulate_eval (short : M.time ≤ T) (x : Blocks n) :
    M.eval (lookup x) = (simulate M pos w).accept (run (simulate M pos w) x T) := by
  induction T,short using Nat.le_induction
  case succ t ht ih => rw [run]; simpa only [simulate,dite_eq_right (not_lt.mpr ht)] using ih
  have state (j : Fin (M.time+1)) : (run (simulate M pos w) x j.val).toFin =
      (M.stateAt (lookup x) j).castLE (w j) := by
    rw [← M.uniform_run_eq_stateAt _ w ((false,false),⟨0,pos⟩)]
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [Fin.val_succ,run,Fin.induction_succ]
      simp only [simulate,dite_eq_left j.isLt,Fin.eta,BitVec.toFin_ofFin,Fin.val_castSucc] at ih ⊢
      rw [ih]
  change _ = M.outputUniform _ false (run _ _ (Fin.last M.time).val).toFin
  rw [state,M.outputUniform_stateAt]

theorem library_test (proof : BinaryStretch) : PaperStretch := by
  intro K pos
  obtain ⟨C,m₀,hC,hm,H⟩ := proof K pos
  refine ⟨C,m₀,hC,hm,fun m e => ?_⟩
  obtain ⟨l,bp,bn,h⟩ := H m e
  refine ⟨l,bp,bn,fun P bd => ?_⟩
  simp only [within,PaperLib.TerminalBranchingProgram.hasTimeSpace_iff] at bd
  let Q := fun r z v => simulate (P r z v) (bp.trans_le bn) (bd r z v).2
  rw [← tallies (K*m) Q P (fun r z v => simulate_eval _ _ _ (bd r z v).1)]
  exact h Q

/-! The frozen bit operations, with Walsh characters from PaperLib. -/
abbrev D := Bool × Bool
abbrev Data (n : ℕ) := D → BitVec n
abbrev Seed (n : ℕ) := Data n × BitVec (5*n)
abbrev Series := ℕ → Bool

def pack : Data n ≃ Blocks n where
  toFun x := ((x (false,false),x (false,true)),(x (true,false),x (true,true)))
  invFun x q := ((if q.2 then Prod.snd else Prod.fst) (if q.1 then x.2 else x.1))
  left_inv x := by funext ⟨i,j⟩; cases i <;> cases j <;> rfl
  right_inv x := rfl

def coeff (x : Data n) :=
  product (product (product (x (false,false)).getLsbD (x (false,true)).getLsbD)
    (x (true,false)).getLsbD) (x (true,true)).getLsbD
def translate (f : Series) (j : ℕ) := product f (fun k => decide (k = j))
def output (b : ℕ) (x : Data n) (z : BitVec (5*n)) : Hypercube b :=
  equivBitVec.symm (Challenge.extend b (pack x) z)
def phase (S : Finset (Fin b)) (x : Data n) (z : BitVec (5*n)) : ℝ :=
  walshChar S (output b x z)

theorem output_at (x : Data n) (z : BitVec (5*n)) (i : Fin b) :
    output b x z i = parity (fun j => translate (coeff x) i j && z.getLsbD j) (5*n) := by
  change (Challenge.extend b (pack x) z).getLsbD i.val = _
  rw [Challenge.extend,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD]
  simp [pack,translate,coeff]

theorem parity_add (a c : Series) (k : ℕ) :
    parity (fun i => a i ^^ c i) k = (parity a k ^^ parity c k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [parity,ih,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem phase_add (S : Finset (Fin b)) (x : Data n) (z : BitVec (5*n))
    (i : D) (a c : BitVec n) :
    phase S (Function.update x i a) z * phase S (Function.update x i c) z =
      phase S (Function.update x i (a ^^^ c)) z := by
  simp only [phase,← walshChar_xorVec]
  congr 1
  funext t
  rcases i with ⟨_|_,_|_⟩ <;>
    simp [xorVec_apply,output_at,translate,coeff,product,BitVec.getLsbD_xor,
      Bool.and_xor_distrib_left,Bool.and_xor_distrib_right,parity_add]

theorem phase_xor (S : Finset (Fin b)) (x : Data n) (z w : BitVec (5*n)) :
    phase S x (z ^^^ w) = phase S x z * phase S x w := by
  simp only [phase,← walshChar_xorVec]
  congr 1
  funext t
  simp only [xorVec_apply,output_at,BitVec.getLsbD_xor,Bool.and_xor_distrib_left,parity_add]

/-! Locate a bit of the free word z that reverses a given nonempty parity. -/

theorem sparse (f : Series) (k t : ℕ) (a : Bool)
    (e : ∀ r, r < k → f r = (a && decide (r = t))) :
    parity f k = (a && decide (t < k)) := by
  induction k <;> simp only [parity] <;> grind

def first (f : Series) (t : ℕ) := f t = true ∧ ∀ j, j < t → f j = false

theorem first.mul {u v : Series} {i j : ℕ} (a : first u i) (c : first v j) :
    first (product u v) (i+j) := by
  have e (k) (hk : k ≤ i+j) : product u v k = decide (k = i+j) := by
    rw [product,sparse _ _ i (decide (k = i+j))]
    all_goals grind [first]
  exact ⟨by simp [e _ le_rfl],fun k hk => by simp [e _ hk.le,hk.ne]⟩

theorem leading {z : BitVec n} (h : z ≠ 0) :
    ∃ i, i < n ∧ first z.getLsbD i := by
  have e := BitVec.getLsbD_true_ctz_of_ne_zero h
  exact ⟨_,BitVec.lt_of_getLsbD e,e,fun _ h => BitVec.getLsbD_false_of_lt_ctz h⟩

theorem coeff_nonzero {x : Data n} (nz : ∀ i, x i ≠ 0) :
    ∃ i, i < 4*n ∧ first (coeff x) i := by
  obtain ⟨a,ha,ea⟩ := leading (nz (false,false))
  obtain ⟨c,hc,ec⟩ := leading (nz (false,true))
  obtain ⟨d,hd,ed⟩ := leading (nz (true,false))
  obtain ⟨e,he,ee⟩ := leading (nz (true,true))
  exact ⟨a+c+d+e, by omega, ((ea.mul ec).mul ed).mul ee⟩

theorem basis (x : Data n) (t : ℕ) (ht : t < 5*n) (j : Fin b) :
    output b x (1#(5*n) <<< t) j = translate (coeff x) j t := by
  have bit (i) : (1#(5*n) <<< t).getLsbD i = decide (i = t) := by
    rw [← BitVec.twoPow_eq,BitVec.getLsbD_twoPow]; simp [ht,eq_comm]
  rw [output_at,sparse _ _ t (translate (coeff x) j t)]
  · simp [ht]
  intro i _
  by_cases h : i = t <;> simp [bit,h]

theorem phase_mean {S : Finset (Fin b)} (s : S.Nonempty) (fit : b ≤ n)
    {x : Data n} (nz : ∀ i, x i ≠ 0) : 𝔼 z, phase S x z = 0 := by
  obtain ⟨i,hi,a⟩ := coeff_nonzero nz
  let j := S.min' s
  have ht : i+j.val < 5*n := by omega
  have h (r : Fin b) : first (translate (coeff x) r) (i+r.val) :=
    a.mul (j := r.val) ⟨by simp,fun t lt => by simp [lt.ne]⟩
  let w := 1#(5*n) <<< (i+j.val)
  have neg : phase S x w = -1 := by
    unfold phase walshChar
    rw [prod_eq_single_of_mem j (min'_mem _ s)]
    · rw [basis _ _ ht,(h j).1]; rfl
    · intro k hk ne
      have lt : j < k := lt_of_le_of_ne (min'_le _ _ hk) (Ne.symm ne)
      rw [basis _ _ ht,(h k).2 _ (by omega)]; rfl
  have inv : Function.Involutive (fun z => z ^^^ w) :=
    fun z => by simp [BitVec.xor_assoc]
  have e := Fintype.expect_equiv inv.toPerm (fun z => phase S x (z ^^^ w))
    (phase S x) (fun _ => rfl)
  simp only [phase_xor,neg,mul_neg_one,expect_neg_distrib] at e
  linarith

/-! Take four differences at once, on the cube used by the library's
multiparty discrepancy theorem. Only coincident flips can survive. -/
section
variable {A : Type}

theorem corners (S : Finset (Fin b)) (z : BitVec (5*n))
    (T : Finset D) (x y : Data n) :
    (∏ I ∈ T.powerset, phase S (I.piecewise y x) z) =
      phase S (T.piecewise (fun i => x i ^^^ y i) x) z := by
  induction T using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_powerset_insert hi, ← prod_mul_distrib]
    let a := update x i (x i ^^^ y i)
    have step (U : Finset D) (hu : U ∈ T.powerset) :
        phase S (U.piecewise y x) z * phase S ((insert i U).piecewise y x) z =
          phase S (U.piecewise y a) z := by
      have h : i ∉ U := fun e => hi (mem_powerset.mp hu e)
      rw [piecewise_insert, ← U.update_piecewise_of_notMem _ _ h]
      simpa only [U.update_piecewise_of_notMem _ _ h,update_eq_self] using
        phase_add S (U.piecewise y x) z i (x i) (y i)
    rw [prod_congr rfl step, ih a]
    congr 1
    funext j
    by_cases e : j = i <;> simp [a,piecewise,e,hi]

def move (v : A → BitVec n) (a : D → A) (w : Seed n) : Seed n :=
  (fun i => w.1 i ^^^ v (a i),w.2)

theorem cancel_cube (v : A → BitVec n) (S : Finset (Fin b)) (w : Seed n)
    (a c : D → A) :
    (∏ I ∈ (univ : Finset D).powerset, phase S (move v (I.piecewise c a) w).1 w.2) =
      phase S (fun i => v (a i) ^^^ v (c i)) w.2 := by
  have e (I : Finset D) : (move v (I.piecewise c a) w).1 =
      I.piecewise (move v c w).1 (move v a w).1 := by
    funext i
    by_cases h : i ∈ I <;> simp [move,piecewise,h]
  simp only [e, corners, piecewise_univ]
  refine congrArg (fun x => phase S x w.2) (funext fun i => ?_)
  simp only [move,← BitVec.xor_assoc,BitVec.xor_left_inj]
  rw [BitVec.xor_comm (w.1 i),BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

variable [Fintype A]

theorem surviving [Nonempty A] {S : Finset (Fin b)} (s : S.Nonempty) (fit : b ≤ n)
    (v : A → BitVec n) (hv : Injective v) (a : D → A) :
    (𝔼 c : D → A, 𝔼 w : Seed n, phase S (fun i => v (a i) ^^^ v (c i)) w.2)
      ≤ 4 / Fintype.card A := by
  classical
  refine le_trans (b := 𝔼 c : D → A, ∑ i, if a i = c i then (1:ℝ) else 0)
    (expect_le_expect fun c _ => ?_) ?_
  · rw [sum_boole]
    by_cases h : ∃ i, a i = c i
    · refine (expect_le univ_nonempty fun _ _ =>
        (le_abs_self _).trans (abs_walshChar _ _).le).trans ?_
      exact_mod_cast card_pos.mpr (by simpa [filter_nonempty_iff] using h)
    · have ne : ∀ i, v (a i) ^^^ v (c i) ≠ (0 : BitVec n) :=
        fun i e => h ⟨i,hv (BitVec.xor_eq_zero_iff.mp e)⟩
      rw [Fintype.expect_comp_snd (phase S _),phase_mean s fit ne]
      positivity
  · rw [expect_sum_comm]
    conv_lhs => enter [2,i]; rw [expect_pi_eval i (fun j => if a i = j then (1:ℝ) else 0)]
    simp [D,nsmul_eq_mul,div_eq_mul_inv]

theorem cube_bound [Nonempty A] {S : Finset (Fin b)} (s : S.Nonempty) (fit : b ≤ n)
    (v : A → BitVec n) (hv : Injective v) (g : Seed n → D → (D → A) → ℝ)
    (free : ∀ w i a e, g w i (update a i e) = g w i a)
    (small : ∀ w i a, |g w i a| ≤ 1) :
    (𝔼 w : Seed n, 𝔼 a, phase S (move v a w).1 w.2 * ∏ i, g w i a) ^ 16 ≤
      4 / Fintype.card A := by
  refine (pow_two_pow_expect_le_expect_pow_two_pow _ _ 4).trans ?_
  refine (expect_le_expect fun w _ =>
    Cslib.Communication.NOF.pow_expect_mul_prod_le (X := fun _ : D => A)
      univ (fun a => phase S (move v a w).1 w.2) (g w)
      (fun i _ => free w i) (fun i _ => small w i)).trans ?_
  simp only [cancel_cube]
  rw [expect_comm, ← Fintype.expect_const (ι := D → A) (4 / (Fintype.card A : ℝ))]
  exact expect_le_expect fun a _ => by rw [expect_comm]; exact surviving s fit v hv a

variable {L h B d : ℕ}

/-! A profile consists of two checks. Each passing check admits a
fixed fraction of the flips on either of its words. Replaying the
same check after its two allowed flips gives the same decision. -/
variable {ρ : ℝ} {v : A → BitVec n}

def side (v : A → BitVec n) (c : Bool) (a : D → A) (w : Seed n) : Seed n :=
  (fun i => if i.1 = c then w.1 i ^^^ v (a i) else w.1 i,w.2)

structure Panel (v : A → BitVec n) (ρ : ℝ) where
  pass : Bool → Seed n → Bool
  gate : Bool → Seed n → A → Bool
  density : ∀ c w, (𝔼 a, if gate c w a then (1:ℝ) else 0) = if pass c w then ρ else 0
  stable : ∀ c w a, gate c w (a (c,false)) → gate c w (a (c,true)) →
    gate c (side v c a w) = gate c w

namespace Panel
variable (P : Panel v ρ)

def keep (w : Seed n) : ℝ := if P.pass false w && P.pass true w then 1 else 0

def paid (w : Seed n) (a : D → A) : ℝ :=
  ∏ i : D, if P.gate i.1 w (a i) then (1:ℝ) else 0

theorem mean (w : Seed n) : (𝔼 a, P.paid w a) = ρ^4 * P.keep w := by
  unfold paid
  rw [← Fintype.prod_expect (α := fun _ : D => A)
    (fun i a => if P.gate i.1 w a then (1:ℝ) else 0)]
  simp only [P.density, D, Fintype.prod_prod_type, Fintype.prod_bool, keep]
  cases P.pass false w <;> cases P.pass true w <;> simp; ring

omit [Fintype A] in
theorem twice (w : Seed n) (c : Bool) (a : D → A) :
    side v c a (side v c a w) = w := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases h : i.1 = c <;> simp [side,h,BitVec.xor_assoc]

theorem joint (w : Seed n) (c : Bool) (a : D → A) :
    (P.gate c (side v c a w) (a (c,false)) && P.gate c (side v c a w) (a (c,true))) =
    (P.gate c w (a (c,false)) && P.gate c w (a (c,true))) := by
  have f := P.stable c w a
  have g := P.stable c (side v c a w) a
  rw [twice] at g
  grind

def weight (w : Seed n) (i : D) (a : D → A) : ℝ :=
  if P.gate i.1 (side v (!i.1) a w) (a (i.1,!i.2)) then 1 else 0

theorem independent (w : Seed n) (i : D) (a : D → A) (e : A) :
    P.weight w i (update a i e) = P.weight w i a := by
  have h : side v (!i.1) (update a i e) w = side v (!i.1) a w := by
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases eq : j = i <;> simp [side,eq]
  have ne : (i.1,!i.2) ≠ i := by cases i; simp
  simp only [weight,h,update_of_ne ne]

theorem shifted (w : Seed n) (a : D → A) :
    P.paid (move v a w) a = ∏ i, P.weight w i a := by
  rw [paid, Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine prod_congr rfl fun c _ => ?_
  have h : side v c a (side v (!c) a w) = move v a w := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with ⟨i,j⟩; cases c <;> cases i <;> rfl
  have t := P.joint (side v (!c) a w) c a
  rw [h] at t
  simp only [Fintype.prod_bool,weight,Bool.not_true,Bool.not_false]
  split_ifs <;> simp_all only [zero_mul, mul_zero, one_mul] <;> grind

theorem correlation [Nonempty A] {S : Finset (Fin b)} (s : S.Nonempty)
    (fit : b ≤ n) (hv : Injective v) :
    (ρ^4 * 𝔼 w : Seed n, phase S w.1 w.2 * P.keep w) ^ 16 ≤ 4 / Fintype.card A := by
  refine le_trans (b := _) ?_ (cube_bound s fit v hv P.weight P.independent
    (fun _ _ _ => by unfold weight; split <;> norm_num))
  apply le_of_eq
  congr 1
  simp only [← P.shifted,mul_expect]
  conv_lhs => enter [2,w]; rw [mul_left_comm,← P.mean,mul_expect]
  rw [expect_comm,expect_comm (f := fun (w : Seed n) (a : D → A) =>
    phase S (move v a w).1 w.2 * P.paid (move v a w) a)]
  refine expect_congr rfl fun a _ => ?_
  have inv : Involutive (move v a) := fun _ =>
    Prod.ext (funext fun _ => by simp [move,BitVec.xor_assoc]) rfl
  exact (Fintype.expect_equiv inv.toPerm _ (fun w => phase S w.1 w.2 * P.paid w a)
    (fun _ => rfl)).symm

end Panel
end

/-! Each check discloses a set of missed positions. Use the library's
fixed-weight layer and its count of words contained in a given support. -/

abbrev Shift (n h : ℕ) := ↥(weightLayer n h)
def flip (a : Shift n h) : BitVec n := equivBitVec a.val

theorem flip_inj : Function.Injective (flip (n := n) (h := h)) :=
  fun _ _ e => Subtype.ext (equivBitVec.injective e)

def ratio (n L h : ℕ) : ℝ := (L.choose h : ℝ) / n.choose h
def room (S : Finset (Fin n)) : Fin n → Bool := fun j => decide (j ∈ S)

theorem inside (S : Finset (Fin n)) :
    (𝔼 a : Shift n h, if a.val ≤ room S then (1:ℝ) else 0) = ratio n #S h := by
  have e : weight (room S) = #S := by simp [room,weight]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, card_weightLayer]
  change (∑ a ∈ (weightLayer n h).attach, if a.val ≤ room S then (1:ℝ) else 0) / _ = _
  rw [sum_attach _ (fun a => if a ≤ room S then (1:ℝ) else 0), sum_boole,
    weightLayer,filter_comm,filter_filter,card_filter_le_and_weight_eq,e,ratio]

theorem untouched {S : Finset (Fin n)} {a : Shift n h} (ha : a.val ≤ room S)
    {j : Fin n} (hj : j ∉ S) : (flip a).getLsbD j.val = false := by
  rw [flip,getLsbD_equivBitVec]
  exact le_bot_iff.mp (by simpa [room,hj] using ha j : a.val j ≤ false)

abbrev Check (n L h : ℕ) := Panel (flip (n := n) (h := h)) (ratio n L h)

/-! Even the unweighted library cube inequality leaves enough room to
sum over all profiles. The parameter d is at least 22 in the final bound. -/

theorem density_gain (small : 8*h ≤ L) (size : n = 2^d * L) :
    1 ≤ (2:ℝ)^((4*d+1)*h) * ratio n L h ^ 4 := by
  have le : L ≤ n := by rw [size]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have e := PaperLib.Combinatorics.SetFamily.choose_sub_div_choose_eq_prod
    h (n-h) (n-L) (by omega)
  rw [show h+(n-h)=n by omega,show n-(n-L)=L by omega] at e
  have card : #(Icc 1 h) = h := by simp
  rw [ratio,e,pow_mul,← prod_pow,← show ∏ _ ∈ Icc 1 h, (2:ℝ)^(4*d+1) = _ from
    (prod_const _).trans (congrArg _ card),← prod_mul_distrib]
  refine one_le_prod₀ fun i hi => ?_
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  rw [div_pow,← mul_div_assoc,one_le_div (by positivity)]
  norm_cast
  refine (Nat.pow_le_pow_left (show n-h+i ≤ n by omega) 4).trans ?_
  rw [size,mul_pow,pow_succ 2 (4*d),Nat.mul_comm 4 d,pow_mul,mul_assoc]
  apply Nat.mul_le_mul_left
  have z := Nat.pow_le_pow_left (show 7*L ≤ 8*(2^d*L-h-(2^d*L-L)+i) by omega) 4
  rw [mul_pow,mul_pow] at z
  norm_num at z
  omega

structure Parameters (n L h B d : ℕ) : Prop where
  big : 5 ≤ d
  pos : 0 < h
  small : 8*h ≤ L
  size : n = 2^d*L
  scale : n = 2^(74*d)*h
  room : 4*B ≤ h

theorem Panel.bound (P : Check n L h) (p : Parameters n L h B d)
    {S : Finset (Fin b)} (s : S.Nonempty) (fit : b ≤ n) :
    2^(2*h) * |𝔼 w : Seed n, phase S w.1 w.2 * P.keep w| ≤ 1 := by
  have hn : h ≤ n := by rw [p.scale]; exact Nat.le_mul_of_pos_left _ (by positivity)
  let _ : Nonempty (Shift n h) := (weightLayer_nonempty hn).to_subtype
  have bound := P.correlation s fit flip_inj
  rw [Fintype.card_coe,card_weightLayer] at bound
  let m := 𝔼 w : Seed n, phase S w.1 w.2 * P.keep w
  have pos := p.pos
  have hJ := Real.div_pow_le_choose pos hn
  rw [show (n:ℝ)/(h:ℝ) = 2^(74*d) by rw [p.scale];push_cast;field_simp,← pow_mul] at hJ
  let a := (2:ℝ)^((4*d+1)*h)
  let t := (2:ℝ)^(2*h)
  have ha : 1 ≤ a * ratio n L h ^ 4 := density_gain p.small p.size
  have J := lt_of_lt_of_le (by positivity : (0:ℝ) < _) hJ
  have budget : (t * a)^16 * 4 ≤ (n.choose h : ℝ) := by
    apply le_trans _ hJ
    unfold t a
    rw [← pow_add,← pow_mul, show (4:ℝ) = 2^2 by norm_num,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith [Nat.mul_le_mul_right h p.big]
  have step : t * |m| ≤ (t * a) * |ratio n L h ^ 4 * m| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ ratio n L h ^ 4 by positivity),mul_assoc,← mul_assoc a]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg m)
      ha) (by unfold t; positivity)
  refine step.trans (le_of_pow_le_pow_left₀ (n := 16) (by decide) (by norm_num) ?_)
  rw [one_pow,mul_pow,Even.pow_abs (by decide : Even 16)]
  refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ J,one_mul]
  exact budget

def Approx (L h B : ℕ) (P : Seed n → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (R : I → Check n L h),
    Fintype.card I ≤ 2^h ∧
    2^(4*B) * (𝔼 w, |P w - ∑ i, (R i).keep w|) ≤ 1

theorem sum_scaled {I : Type} [Fintype I] {a c : ℝ} (ha : 0 ≤ a)
    (f : I → ℝ) (e : ∀ i, a * |f i| ≤ c) :
    a * |∑ i, f i| ≤ (Fintype.card I : ℝ) * c := by
  rw [← abs_of_nonneg ha,← abs_mul,mul_sum,← card_univ]
  exact abs_sum_le_card_mul _ fun i _ => by rw [abs_mul,abs_of_nonneg ha]; exact e i

theorem spend {a b c : ℕ} {x : ℝ} (fit : b + a ≤ c) (pos : 0 ≤ x)
    (e : 2^c * x ≤ 2^a) : 2^b * x ≤ 1 := by
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2^a by positivity)).mp
  rw [mul_one,← mul_assoc,← pow_add,add_comm a]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) fit) pos).trans e

theorem combine (p : Parameters n L h B d) {S : Finset (Fin b)}
    (s : S.Nonempty) (fit : b ≤ n) {P : Seed n → ℝ} (q : Approx L h B P) :
    2^(4*B) * |𝔼 w, phase S w.1 w.2 * P w| ≤ 2 := by
  obtain ⟨I,fi,R,num,err⟩ := q
  let f := fun w : Seed n => phase S w.1 w.2
  let g := fun i => 𝔼 w, f w * (R i).keep w
  let r := fun w => f w * (P w - ∑ i, (R i).keep w)
  have sum : (2:ℝ)^(4*B) * |∑ i, g i| ≤ 1 := by
    refine spend (show 4*B+h ≤ 2*h by have := p.room; omega) (abs_nonneg _) ?_
    refine (sum_scaled (a := (2:ℝ)^(2*h)) (by positivity) g
      (fun i => (R i).bound p s fit)).trans ?_
    rw [mul_one]; exact_mod_cast num
  have loss : (2:ℝ)^(4*B) * |𝔼 w, r w| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (abs_expect_le _ _) (by positivity)).trans ?_
    simpa only [r,f,phase,abs_mul,abs_walshChar,one_mul] using err
  have split : 𝔼 w, f w * P w = (𝔼 w, r w) + ∑ i, g i := by
    simp only [r,g,mul_sub,mul_sum,expect_sub_distrib,expect_sum_comm,sub_add_cancel]
  change 2^(4*B) * |𝔼 w, f w * P w| ≤ (2:ℝ)
  rw [split]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  linarith

theorem card_bits (m : ℕ) : Fintype.card (BitVec m) = 2^m :=
  (Fintype.card_congr Cslib.BitString.equivBitVec.symm).trans (card_hypercube m)

theorem card_seed : Fintype.card (Seed n) = 2^(9*n) := by
  simp [Seed,Data,D,card_bits,← pow_mul,← pow_add]
  omega

/-! Walsh inversion on all suffix bits. Each candidate suffix, pad and
free word can select an entirely different decision branching program. -/

def term (v : BitVec b) (S : Finset (Fin b)) (w : Seed n) : ℝ :=
  walshChar S (equivBitVec.symm v) * phase S w.1 w.2 - if S = ∅ then 1 else 0

theorem component (u : Parameters n L h B d) (fit : b ≤ n)
    {A : Seed n → ℝ} (proof : Approx L h B A) (v : BitVec b) (S : Finset (Fin b)) :
    2^(4*B) * |∑ w, term v S w * A w| ≤ 2 * (2:ℝ)^(9*n) := by
  by_cases e : S = ∅
  · simp [term,e,phase]
  simp only [term,ite_eq_right e,sub_zero,mul_assoc,← mul_sum,abs_mul,abs_walshChar,one_mul]
  have a := combine u (nonempty_iff_ne_empty.mpr e) fit proof
  rw [Fintype.expect_eq_sum_div_card,card_seed,Nat.cast_pow,Nat.cast_ofNat,
    abs_div,abs_of_pos (show (0:ℝ) < 2^(9*n) by positivity),← mul_div_assoc] at a
  exact (div_le_iff₀ (by positivity)).mp a

def vote (P : Family n p b) (r : BitVec p) (v : BitVec b) (w : Seed n) : ℝ :=
  if (P r w.2 v).eval (lookup (pack w.1)) then 1 else 0

theorem collect (A : BitVec b → Seed n → ℝ) (w : Seed n) :
    (2:ℝ)^b * A (Challenge.extend b (pack w.1) w.2) w - ∑ v, A v w =
      ∑ v, ∑ S, term v S w * A v w := by
  simp only [← sum_mul]
  simp only [term,phase,output,sum_sub_distrib,Fintype.sum_ite_eq' ∅ (fun _ => (1:ℝ)),
    sum_powerset_walshChar_mul_walshChar,Equiv.apply_eq_iff_eq,sub_mul,one_mul]
  simp [ite_mul]

theorem expand (P : Family n p b) : (tally P : ℝ) =
    ∑ r, ∑ v, ∑ S, ∑ w, term v S w * vote P r v w := by
  let e : Seed n ≃ Input n := pack.prodCongr (Equiv.refl _)
  simp only [tally,Int.cast_sum,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    apply_ite ((↑) : ℤ → ℝ), Int.cast_zero, Int.cast_one]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum,← sum_sub_distrib,← Equiv.sum_comp e]
  change (∑ w : Seed n, ((2:ℝ)^b * vote P r (Challenge.extend b (pack w.1) w.2) w -
    ∑ v, vote P r v w)) = _
  simp only [collect (vote P r)]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem full_error (u : Parameters n L h B d) (fit : b ≤ n)
    (P : Family n p b) (proof : ∀ r v, Approx L h B (vote P r v)) :
    2^(4*B) * (tally P).natAbs ≤ 2^(p+b+b+1+9*n) := by
  have e := sum_scaled (a := (2:ℝ)^(4*B)) (by positivity)
    (fun r => ∑ v, ∑ S, ∑ w, term v S w * vote P r v w) (fun r =>
      sum_scaled (by positivity) (fun v => ∑ S, ∑ w, term v S w * vote P r v w) (fun v =>
        sum_scaled (by positivity) (fun S => ∑ w, term v S w * vote P r v w)
          (component u fit (proof r v) v)))
  rw [← expand,card_bits,card_bits,Fintype.card_finset,Fintype.card_fin] at e
  have r : (2:ℝ)^(4*B) * |(tally P : ℝ)| ≤ 2^(p+b+b+1+9*n) := by
    push_cast at e
    simpa only [pow_add,pow_one,mul_assoc] using e
  apply (Nat.cast_le (α := ℝ)).mp
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs] using r

section
variable {r l k t u η : ℕ}

/-! Changing one colour can only affect the positions read in its interval.
Efron–Stein controls the two counts simultaneously. -/
abbrev Trace (n r : ℕ) := Fin r → Finset (Fin n)
abbrev Dye (r : ℕ) := Fin r → Bool

def touches (F : Trace n r) (i : Fin n) := univ.filter fun j => i ∈ F j
def free (F : Trace n r) (y : Dye r) (c : Bool) : Finset (Fin n) :=
  univ.filter fun i => ∀ j ∈ touches F i, y j = !c
def count (F : Trace n r) (c : Bool) (y : Dye r) : ℝ := #(free F y c)
def mean (F : Trace n r) := ∑ i, (2:ℝ)⁻¹ ^ #(touches F i)

theorem mean_count (F : Trace n r) (c : Bool) :
    𝔼 y, count F c y = mean F := by
  simp only [count,free,← sum_boole,expect_sum_comm,mean]
  exact sum_congr rfl fun i _ =>
    expect_ite_forall_mem_eq (touches F i) (fun _ => !c)

theorem plenty (F : Trace n r) (cap : ∀ a, #(F a) ≤ t)
    (limit : r*t ≤ k*n) (size : n = 2^(k+4)*L) (pos : 0 < L) : 16*(L:ℝ) ≤ mean F := by
  have hn : 0 < n := by rw [size]; positivity
  have bound : ∑ i, #(touches F i) ≤ k*n := by
    have load : ∑ i, #(touches F i) = ∑ j, #(F j) := by
      simpa [bipartiteBelow,bipartiteAbove,touches] using
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i j => i ∈ F j) (s:=univ) (t:=univ)
    rw [load]
    exact (sum_le_sum (s := univ) (fun i _ => cap i)).trans (by simpa using limit)
  have e := Real.geom_mean_le_arith_mean univ (fun _ : Fin n => (1:ℝ))
    (fun i => (2:ℝ)⁻¹ ^ #(touches F i)) (by intros; norm_num)
    (by simpa using hn) (by intros; positivity)
  simp only [Real.rpow_one,one_mul,Finset.prod_pow_eq_pow_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  have z : (2:ℝ)⁻¹ ^ k ≤ mean F / n := by
    apply le_trans _ e
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) bound) (by positivity))
    rw [pow_mul,Real.pow_rpow_inv_natCast (by positivity) hn.ne']
  rw [le_div_iff₀ (by positivity),inv_pow,inv_mul_le_iff₀ (by positivity)] at z
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^k)).mp
    ((show 2^k * (16*(L:ℝ)) = n by rw [size]; push_cast; ring).le.trans z)

theorem simultaneous (F : Trace n r) (cap : ∀ j, #(F j) ≤ t)
    (limit : r*t ≤ k*n) (size : n = 2^(k+4)*L) (pos : 0 < L) (spread : r*t^2 ≤ L^2) :
    ∃ y, ∀ c, 8*L ≤ #(free F y c) := by
  have bound (c : Bool) (j : Fin r) (y : Dye r) (a b : Bool) :
      count F c (update y j a) ≤ count F c (update y j b) + t := by
    have sub : free F (update y j a) c ⊆ free F (update y j b) c ∪ F j := by
      intro i
      simp only [free,mem_union,mem_filter,mem_univ,true_and,touches]
      grind [Function.update_apply]
    unfold count
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (cap j) _))
  obtain ⟨y,hy⟩ := Fintype.exists_forall_abs_sub_expect_le (count F) (fun _ _ => (t:ℝ))
    (by intros; positivity) (fun c v i a b => abs_le.mpr (by
      constructor <;> linarith [bound c i v a b,bound c i v b a]))
  refine ⟨y,fun c => ?_⟩
  specialize hy c
  simp only [mean_count,sum_const,card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_ofNat] at hy
  have h : Real.sqrt (2*((r:ℝ)*t^2)) ≤ 8*L := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity,by
      nlinarith [show (r:ℝ)*t^2 ≤ (L:ℝ)^2 by exact_mod_cast spread]⟩
  have b : 8*(L:ℝ) ≤ count F c y := by linarith [(abs_le.mp hy).1,plenty F cap limit size pos]
  unfold count at b
  exact_mod_cast b

/-! Bernstein's bound counts samples with replacement whose number
of hits differs from its expectation by more than three thresholds. -/
abbrev Sample (n l : ℕ) := Fin l → Fin n
def hits (S : Finset (Fin n)) (z : Sample n l) := #{j | z j ∈ S}

structure SplitSize (n L u l η B : ℕ) : Prop where
  pos : 0 < L
  width : 0 < u
  n_eq : n = u*L
  l_eq : l = u^2*B
  η_eq : η = u*B
  large : 0 < B
  wide : 4*η ≤ l

def risk (L η : ℕ) (S : Finset (Fin n)) (z : Sample n l) : ℝ :=
  if 3*(η:ℝ) < |(hits S z:ℝ) - η * (#S:ℝ) / L| then 1 else 0

theorem risk_bound (p : SplitSize n L u l η B) (S : Finset (Fin n)) :
    2^(6*B) * (𝔼 z : Sample n l, risk L η S z) ≤ 1 := by
  obtain ⟨hl,hu,n_eq,l_eq,η_eq,hb,wide⟩ := p
  have he : 0 < η := by rw [η_eq]; positivity
  let _ : NeZero n := ⟨by rw [n_eq]; positivity⟩
  let q := (#S:ℝ) / n
  have hq : q ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (card_le_univ S).trans (Fintype.card_fin n).le) (by positivity)
  let D := 2*l*q*(1-q)+2*(3*η)/3
  have ex : -(3*(η:ℝ))^2 / D ≤ -((6*B+1:ℕ):ℝ) := by
    have hd : 0 < D := by have := sub_nonneg.mpr hq; unfold D q; positivity
    rw [neg_div,neg_le_neg_iff,le_div_iff₀ hd,
      show (3*(η:ℝ))^2 = 9*B*l by rw [l_eq,η_eq];push_cast;ring]
    refine mul_le_mul (by exact_mod_cast (show 6*B+1 ≤ 9*B by omega)) ?_ hd.le (by positivity)
    unfold D
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (sq_nonneg (2*q-1)),
      show 4*(η:ℝ) ≤ l by exact_mod_cast wide]
  have bound := PaperLib.Probability.card_sample_abs_weight_sub_gt_le
    (fun j : Fin n => decide (j ∈ S)) l (show 0 < 3*(η:ℝ) by positivity)
  have mu : (l:ℝ) * ((#S:ℝ) / n) = η * (#S:ℝ) / L := by
    rw [show (n:ℝ) = u*(L:ℝ) by exact_mod_cast n_eq,l_eq,η_eq]; push_cast; field_simp
  simp [Cslib.BitString.weight] at bound
  have tail := bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_half_pow _ ex) (by norm_num))
  simp only [Fintype.expect_eq_sum_div_card,risk,sum_boole]
  simpa [hits,Sample,mu,← mul_assoc,← pow_succ,← mul_pow] using!
    mul_le_mul_of_nonneg_left tail (by positivity : 0 ≤ (2:ℝ)^(6*B))

/-! A single sample works across the whole input distribution. The
colouring rule sees only the sample marks, so an interval can be
checked independently once the marks and boundaries have been guessed. -/

def marks (F : Trace n r) (z : Sample n l) : Trace l r :=
  fun j => univ.filter fun i => z i ∈ F j

theorem sample_free (F : Trace n r) (z : Sample n l) (y : Dye r) (c : Bool) :
    #(free (marks F z) y c) = hits (free F y c) z := by
  simp [free,marks,touches,hits]

def pick (η : ℕ) (m : Trace l r) := Classical.epsilon fun y => ∀ c, 4*η ≤ #(free m y c)

def good (L η : ℕ) (F : Trace n r) (z : Sample n l) :=
  ∀ c, L ≤ #(free F (pick η (marks F z)) c)

open scoped Classical in
def discard (L η : ℕ) (F : Trace n r) (z : Sample n l) : ℝ :=
  if good L η F z then 0 else 1

theorem risk_sum (F : Trace n r) (z : Sample n l)
    (exists_y : ∃ y, ∀ c, 8*L ≤ #(free F y c)) (hl : 0 < L) (he : 0 < η) :
    discard L η F z ≤ ∑ y : Dye r, ∑ c : Bool, risk L η (free F y c) z := by
  classical
  unfold discard risk
  rw [← Fintype.sum_prod_type',sum_boole]
  split
  · positivity
  rename_i fail
  by_contra! small
  rw [Nat.cast_lt_one,card_eq_zero,filter_eq_empty_iff] at small
  have control (y : Dye r) (c : Bool) :
      (8*L ≤ #(free F y c) → 4*η ≤ #(free (marks F z) y c)) ∧
      (4*η ≤ #(free (marks F z) y c) → L ≤ #(free F y c)) := by
    rw [sample_free]
    have a := abs_le.mp (le_of_not_gt (small (mem_univ (y,c))))
    field_simp at a
    rw [neg_le,neg_sub,sub_le_iff_le_add,sub_le_iff_le_add] at a
    norm_cast at a
    constructor <;> intro h <;> nlinarith
  apply fail
  obtain ⟨y,hy⟩ := exists_y
  have e := Classical.epsilon_spec (p := fun v => ∀ c, 4*η ≤ #(free (marks F z) v c))
    ⟨y,fun c => (control y c).1 (hy c)⟩
  exact fun c => (control _ c).2 (e c)

theorem one_schedule (F : Trace n r) (size : SplitSize n L u l η B)
    (exists_y : ∃ y, ∀ c, 8*L ≤ #(free F y c)) (tiny : 4*B + (r+1) ≤ 6*B) :
    2^(4*B) * (𝔼 z : Sample n l, discard L η F z) ≤ 1 := by
  refine spend tiny (expect_nonneg (fun z _ => by unfold discard; split <;> norm_num)) ?_
  refine (mul_le_mul_of_nonneg_left (expect_le_expect
    (fun z _ => risk_sum (η := η) F z exists_y size.pos
      (by rw [size.η_eq]; exact Nat.mul_pos size.width size.large))) (by positivity)).trans ?_
  simp only [expect_sum_comm,mul_sum]
  have b := sum_le_sum (s := univ) (fun y : Dye r => fun _ =>
    sum_le_sum (s := univ) (fun c : Bool => fun _ => risk_bound size (free F y c)))
  simpa [Dye,Fintype.card_fun,pow_succ] using b

theorem fixed_sample {W : Type} [Fintype W] (run : W → Trace n r)
    (size : SplitSize n L u l η B) (cap : ∀ w j, #(run w j) ≤ t)
    (limit : r*t ≤ k*n) (exact_n : n = 2^(k+4)*L)
    (spread : r*t^2 ≤ L^2) (tiny : 4*B + (r+1) ≤ 6*B) [Nonempty W] :
    ∃ z : Sample n l, 2^(4*B) * (𝔼 w, discard L η (run w) z) ≤ 1 := by
  have hn : 0 < n := size.n_eq.symm ▸ Nat.mul_pos size.width size.pos
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have m (w : W) := one_schedule (run w) size
    (simultaneous _ (cap w) limit exact_n size.pos spread) tiny
  have e := expect_le_expect (s := univ) (fun w _ => m w)
  rw [Fintype.expect_const,← mul_expect,expect_comm,mul_expect] at e
  simpa using exists_le_of_expect_le univ_nonempty e

end

open QueryComplexity
variable {r l k u : ℕ}

/-! Unroll one interval as a PaperLib tree on positions. A position
holds four bits. Each transition uses just the bit the reader asked for. -/
variable (P : Program n B)

def column (x : Data n) (j : Fin n) (i : D) := (x i).getLsbD j.val

def interval : ℕ → ℕ → BitVec B → DTree (Fin n) (D → Bool) (BitVec B)
  | 0, _, s => .leaf s
  | t+1, a, s => .node (P.query a s).2 fun v =>
      interval t (a+1) (P.next a s (v (P.query a s).1))

def chunk (x : Data n) (t a : ℕ) (s : BitVec B) :=
  ((interval P t a s).eval (column x),(interval P t a s).queriedSet (column x))

theorem chunk_size (x : Data n) (t a : ℕ) (s : BitVec B) :
    #(chunk P x t a s).2 ≤ t := by
  apply ((interval P t a s).card_queriedSet_le_cost (column x)).trans
  induction t generalizing a s with
  | zero => simp [interval]
  | succ t ih => rw [interval,DTree.cost_node,Nat.add_comm 1]; exact Nat.succ_le_succ (ih _ _)

theorem reach (x : Data n) (a t : ℕ) :
    (chunk P x t a (run P (pack x) a)).1 = run P (pack x) (a+t) := by
  have e (q : Address n) : lookup (pack x) q = column x q.2 q.1 := by
    rcases q with ⟨⟨i,j⟩,k⟩; cases i <;> cases j <;> rfl
  induction t generalizing a with
  | zero => simp [chunk,interval]
  | succ t ih =>
    rw [show a+t.succ = a+1+t by omega, ← ih (a+1)]
    simp only [chunk,interval,DTree.eval_node,run,e]

theorem replay_chunk (x y : Data n) (t a : ℕ) (s : BitVec B)
    (same : ∀ j ∈ (chunk P x t a s).2, column y j = column x j) :
    chunk P y t a s = chunk P x t a s :=
  Prod.ext ((interval P t a s).eval_eq_of_eqOn_queriedSet same)
    (PaperLib.QueryComplexity.queriedSet_eq_of_eqOn_queriedSet (interval P t a s)
      (fun j hj => (same j hj).symm)).symm

/-! A profile gives the states at all cuts and the sample marks in
each interval. Each colour checks only the intervals assigned to it. -/
abbrev Reader (n B : ℕ) := BitVec (5*n) → Program n B
abbrev Cuts (r B : ℕ) := Fin (r+1) → BitVec B
abbrev Profile (r B l : ℕ) := Cuts r B × Trace l r

theorem profile_count : Fintype.card (Profile r B l) = 2^(B*(r+1)+r*l) := by
  simp [Profile,Cuts,Trace,card_bits,← pow_mul,← pow_add,Nat.mul_comm l r]

def pool (L : ℕ) (S : Finset (Fin n)) :=
  Classical.epsilon fun T => T ⊆ S ∧ #T = L

theorem pool_spec {L : ℕ} {S : Finset (Fin n)} (h : L ≤ #S) :
    pool L S ⊆ S ∧ #(pool L S) = L :=
  Classical.epsilon_spec (exists_subset_card_eq h)

theorem mem_free {F : Trace n r} {y : Dye r} {c : Bool} {j : Fin n} :
    j ∈ free F y c ↔ ∀ i, y i = c → j ∉ F i := by
  cases c <;> simp [free,touches] <;> grind

variable (A : Reader n B) (t : ℕ)
def block (s : Cuts r B) (w : Seed n) (i : Fin r) :=
  chunk (A w.2) w.1 t (i.val*t) (s i.castSucc)

def seen (s : Cuts r B) (w : Seed n) : Trace n r :=
  fun i => (block A t s w i).2

def boundary (w : Seed n) : Cuts r B :=
  fun i => run (A w.2) (pack w.1) (i.val*t)

theorem advance (w : Seed n) (i : Fin r) :
    (block A t (boundary A t w) w i).1 = boundary A t w i.succ := by
  simp only [block,boundary,Fin.val_castSucc,Fin.val_succ,Nat.succ_mul]
  exact reach _ _ _ _

variable (z : Sample n l) (L η : ℕ) (R : Profile r B l)
def missed (c : Bool) (w : Seed n) :=
  free (seen A t R.1 w) (pick η R.2) c

def valid (c : Bool) (w : Seed n) :=
  R.1 0 = (A w.2).start ∧ (A w.2).accept (R.1 (Fin.last r)) ∧
  L ≤ #(missed A t η R c w) ∧ ∀ i, pick η R.2 i = c →
    (block A t R.1 w i).1 = R.1 i.succ ∧ marks (seen A t R.1 w) z i = R.2 i

open scoped Classical in
def inspect (h : ℕ) (R : Profile r B l) : Check n L h where
  pass c w := decide (valid A t z L η R c w)
  gate c w a := decide (valid A t z L η R c w ∧ a.val ≤ room (pool L (missed A t η R c w)))
  density c w := by
    by_cases e : valid A t z L η R c w
    · simpa only [e,true_and,decide_eq_true_eq,ite_true,(pool_spec e.2.2.1).2] using
        (inside (h := h) (pool L (missed A t η R c w)))
    · simp [e]
  stable c w a u v := by
    simp only [decide_eq_true_eq] at u v
    let y := side flip c a w
    have e := u.1
    have eq (i) (k : pick η R.2 i = c) : block A t R.1 y i = block A t R.1 w i := by
      unfold block
      apply replay_chunk
      intro j hj
      have out : j ∉ pool L (missed A t η R c w) :=
        fun p => mem_free.mp ((pool_spec e.2.2.1).1 p) i k hj
      funext ⟨d,r⟩
      cases r <;> by_cases b : d = c <;>
        simp only [column,y,side,b,↓reduceIte,BitVec.getLsbD_xor,
          untouched u.2 out,untouched v.2 out,Bool.xor_false]
    have m : missed A t η R c y = missed A t η R c w := by
      ext j
      simp only [missed,mem_free,seen]
      exact forall_congr' fun i => forall_congr' fun k => by rw [eq i k]
    have valid' : valid A t z L η R c y := by
      refine ⟨e.1,e.2.1,m.symm ▸ e.2.2.1,fun i k => ?_⟩
      simp only [marks,seen,eq i k]; exact e.2.2.2 i k
    simp only [← show y = side flip c a w from rfl,valid',m,e]

/-! No multiplicity loss. Agreement at the first cut propagates through
every interval, so at most one profile can pass both checks. -/

def actual (w : Seed n) : Trace n r := seen A t (boundary A t w) w

def record (w : Seed n) : Profile r B l :=
  (boundary A t w,marks (actual A t w) z)

def accepted (r : ℕ) (w : Seed n) :=
  (A w.2).accept (run (A w.2) (pack w.1) (r*t))

theorem certificate (R : Profile r B l) (w : Seed n) :
    (∀ c, valid A t z L η R c w) ↔
    R = record A t z w ∧ accepted A t r w ∧ good L η (actual (r := r) A t w) z := by
  constructor
  · intro ok
    have chain (i : Fin r) := (ok (pick η R.2 i)).2.2.2 i rfl
    have match_cuts : R.1 = boundary A t w := by
      funext i
      induction i using Fin.induction with
      | zero => simpa [boundary,run] using (ok false).1
      | succ i ih =>
        rw [← (chain i).1,← advance]
        simp only [block,ih]
    have match_marks : R.2 = marks (actual A t w) z := by
      funext i
      simpa only [actual,match_cuts] using (chain i).2.symm
    refine ⟨Prod.ext match_cuts match_marks, ?_,fun c => ?_⟩
    · simpa only [accepted,boundary,match_cuts,Fin.val_last] using (ok true).2.1
    · simpa only [actual,missed,match_cuts,match_marks] using (ok c).2.2.1
  · rintro ⟨rfl,yes,ok⟩ c
    refine ⟨?_,yes,ok c,fun i _ => ⟨advance A t w i,rfl⟩⟩
    simp [record,boundary,run]

theorem one_record (r h : ℕ) (w : Seed n) :
    |(if accepted A t r w then (1:ℝ) else 0) -
      ∑ R : Profile r B l, (inspect A t z L η h R).keep w| ≤
      discard L η (actual (r := r) A t w) z := by
  classical
  have e := fun R : Profile r B l => certificate A t z L η R w
  simp only [Bool.forall_bool] at e
  simp only [Panel.keep,inspect,Bool.and_eq_true,decide_eq_true_eq,e,ite_and,
    Fintype.sum_ite_eq' (record (r := r) A t z w)]
  unfold discard
  split_ifs <;> norm_num

structure Budget (n k B r t L u l η h : ℕ) : Prop where
  size : SplitSize n L u l η B
  time : r*t = k*n
  scale : n = 2^(k+4)*L
  spread : r*t^2 ≤ L^2
  tiny : 4*B + (r+1) ≤ 6*B
  short : B*(r+1)+r*l ≤ h

theorem profiles (b : Budget n k B r t L u l η h) :
    Approx L h B (fun w => if accepted A t r w then 1 else 0) := by
  have cap (w : Seed n) (i : Fin r) : #(actual A t w i) ≤ t :=
    chunk_size _ _ _ _ _
  obtain ⟨sample,e⟩ := fixed_sample (actual A t) b.size cap b.time.le b.scale b.spread b.tiny
  refine ⟨Profile r B l,inferInstance,inspect A t sample L η h,?_,?_⟩
  · rw [profile_count]
    exact Nat.pow_le_pow_right (by decide) b.short
  · exact (mul_le_mul_of_nonneg_left (expect_le_expect
      (fun w _ => one_record A t sample L η r h w)) (by positivity)).trans e

theorem covered {p b : ℕ} (bud : Budget n k B r t L u l η h)
    (P : Family n p b) (small : within P B (k*n)) (a : BitVec p) (v : BitVec b) :
    Approx L h B (vote P a v) := by
  have pos : 0 < n := bud.size.n_eq.symm ▸ Nat.mul_pos bud.size.width bud.size.pos
  simp only [within,PaperLib.TerminalBranchingProgram.hasTimeSpace_iff] at small
  let reader : Reader n B := fun f => simulate (P a f v) pos (small a f v).2
  have e : vote P a v = fun w => if accepted reader t r w then 1 else 0 := by
    funext w
    rw [vote,accepted,bud.time,simulate_eval _ pos (small _ _ _).2 (small _ _ _).1]
  rw [e]
  exact profiles reader t L η bud

/-! A profile costs B bits per cut and l bits per interval.
The public layer number need not be stored. -/

theorem sizes (big : 5 ≤ d) (eq : d = k+4) (defu : u = 2^d)
    (space : u^4 ≤ B) (length : n = u^81*B) :
    Parameters n (u^80*B) (u^7*B) B d ∧
    Budget n k B (u^4) (k*(u^77*B)) (u^80*B) u (u^2*B) (u*B) (u^7*B) := by
  have high : 32 ≤ u := defu.symm ▸ Nat.pow_le_pow_right (n := 2) (by decide) big
  have un : 0 < u := by omega
  have pos : 0 < B := lt_of_lt_of_le (by positivity) space
  have scale : n = u*(u^80*B) := by rw [length,← mul_assoc,← pow_succ']
  have grow {i j : ℕ} (ij : i < j) : 32*(u^i*B) ≤ u^j*B := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ high).trans
      ((pow_succ' u i).ge.trans (Nat.pow_le_pow_right un ij)))
  have base := grow (i := 0) (j := 7) (by decide)
  rw [pow_zero,one_mul] at base
  have fit := grow (i := 7) (j := 80) (by decide)
  have small : k ≤ u := by rw [defu]; exact (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self).le
  refine ⟨⟨big,by positivity,by omega,by rw [scale,defu],?_,by omega⟩,
    ⟨⟨by positivity,un,scale,rfl,rfl,pos,?_⟩,?_,by rw [scale,defu,eq],?_,by omega,?_⟩⟩
  · rw [Nat.mul_comm 74 d,pow_mul,← defu,← mul_assoc,← pow_add,length]
  · rw [sq,mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · rw [length]; ring
  · calc
      _ ≤ u^4 * (u*(u^77*B))^2 := by gcongr
      _ = (u^80*B)^2 := by ring
  · have := grow (i := 4) (j := 7) (by decide)
    have := grow (i := 6) (j := 7) (by decide)
    rw [← mul_assoc (u^4),← pow_add,show (4:ℕ)+2=6 by decide,mul_add,mul_one,mul_comm B]
    omega

theorem at_length {k n B p b : ℕ} (large : 1 ≤ k)
    (space : 2^(4*(k+4)) ≤ B) (length : n = 2^(81*(k+4))*B)
    (fit : b ≤ n) (P : Family n p b) (small : within P B (k*n)) :
    2^(4*B) * (tally P).natAbs ≤ 2^(p+b+b+1+9*n) := by
  rw [Nat.mul_comm 4 _,pow_mul] at space
  rw [Nat.mul_comm 81 _,pow_mul] at length
  obtain ⟨a,c⟩ := sizes (by omega) rfl rfl space length (k := k)
  exact full_error a fit P (covered _ _ _ c P small)

/-! Transfer the result at block length n to every sufficiently large
    seed length, using the exact floor in the statement of the test. -/

theorem paper_stretch : PaperStretch := by
  intro K hK
  let k := 18*K
  let d := k+4
  let C := 18 * 2^(81*d)
  let m₀ := 18 * 2^(85*d)
  have large : 2 ≤ C := (by decide : 2 ≤ 18).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have ma : C ≤ m₀ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨C,m₀,large,ma,fun m hm => ?_⟩
  let a := (m / 9).log2
  let n := 2^a
  let b := m / C
  let B := 2^(a-81*d)
  have len : 2^(85*d) ≤ m/9 := by unfold m₀ at hm; omega
  have nine : m/9 ≠ 0 := (lt_of_lt_of_le (by positivity) len).ne'
  have sized : 85*d ≤ a := (Nat.le_log2 nine).mpr len
  have low : 9*n ≤ m := by have : n ≤ m/9 := Nat.log2_self_le nine; omega
  have lt : m/9 < 2^(a+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at lt
  have high : m < 18*n := by unfold n; omega
  have eq : n = 2^(81*d) * B := by
    unfold B n; rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  have few : 2^(4*d) ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
  have cap : b < B := (Nat.div_lt_iff_lt_mul (show 0 < C by omega)).mpr (by
    simpa only [C,Nat.mul_comm B,Nat.mul_assoc,← eq] using high)
  have fit : b ≤ n := cap.le.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  refine ⟨low,Nat.div_pos (ma.trans hm) (by omega),fit,fun P rd => ?_⟩
  have step : K*m ≤ k*n := by
    simpa only [k,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_left K high.le
  have h := at_length (k := k) (by unfold k; omega) few eq fit P
    (fun r z v => (rd r z v).mono cap step)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2) (n := 4*B) (by decide))
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by dsimp only [n,a] at low ⊢; omega)

theorem equivalence : Challenge.BinaryStretch ↔ PaperStretch :=
  ⟨library_test, original_test⟩

end Standard

theorem Extension.binary_stretch : Challenge.BinaryStretch :=
  Standard.original_test Standard.paper_stretch

end
end
