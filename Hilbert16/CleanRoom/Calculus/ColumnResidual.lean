import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorBounds
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorData
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.GraphVerticalJetEstimate
import Hilbert16.CleanRoom.Calculus.HistoryResidual
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.VerticalResidualCuts
import Hilbert16.DifferentialClearing.TaylorResidual
import Hilbert16.PacketCalculus.AmbientJetProducts
/-! # The residual of a square along a vertical curve

The equations of a square are read along a vertical curve band by band. All derivatives through one order are
bounded there, and on every good collar the equations of two bands differ by less than every power of the
height. If the curve satisfies the first equations at the real axis to one order, the equations at a point of
the curve have the size of the same power of its height.
Source: `02-flags.tex:581–634`; `03-separation.tex:115–147`; `04-calculus.tex:835–889`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

/-- The input of the old equations at a state. -/
def stateInput (w : ComplexSpace (n + k) × ComplexSpace q) : ComplexSpace ((n + q) + k) := ordinaryGraphInput w.1 w.2

theorem stateInput_contDiff : ContDiff ℝ (⊤ : ℕ∞) (stateInput : ComplexSpace (n + k) × ComplexSpace q → ComplexSpace ((n + q) + k)) := by
  unfold stateInput ordinaryGraphInput
  refine contDiff_pi.mpr fun j => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) l
    · simp only [Fin.append_left]
      exact (contDiff_apply ℝ ℂ (Fin.castAdd k a)).comp contDiff_fst
    · simp only [Fin.append_left, Fin.append_right]
      exact (contDiff_apply ℝ ℂ a).comp contDiff_snd
  · simp only [Fin.append_right]
    exact (contDiff_apply ℝ ℂ (Fin.natAdd n l)).comp contDiff_fst

/-- Near a state with a representative the comparison equation is the value of this representative.
Source: `04-calculus.tex:93–109,839–855`. -/
theorem CoreSquare.comparison_germ (S : CoreSquare P) {sign : Bool} {j : Fin m} {tag : Tag} {c : Fin q} {w : ComplexSpace (n + k) × ComplexSpace q}
    (r : RepresentativeAt ((S.core c).raw sign ⟨j.castSucc, 0⟩) tag (stateInput w)) :
    (fun v => originalComparisonEquation P sign j tag v c) =ᶠ[𝓝 w]
      ((S.core c).raw sign ⟨j.castSucc, 0⟩).value r.representative ∘ stateInput := by
  have move : ∀ {A A' : PacketAtlas Tag F (n + q) (Fin.append b u)}, A = A' → ∀ {y : ComplexSpace ((n + q) + k)}
      (r : RepresentativeAt (A.raw sign ⟨j.castSucc, 0⟩) tag y),
      ∃ r' : RepresentativeAt (A'.raw sign ⟨j.castSucc, 0⟩) tag y, r'.value = r.value := by
    rintro A _ rfl y r
    exact ⟨r, rfl⟩
  have near := stateInput_contDiff.continuous.continuousAt.eventually
    ((((S.core c).raw sign ⟨j.castSucc, 0⟩).domain_open r.representative).mem_nhds r.contains)
  filter_upwards [near] with v hv
  obtain ⟨r', same⟩ := move (S.atlas c) (y := stateInput v) ⟨r.representative, hv, r.same_lift⟩
  exact (originalComparisonEquation_value c r').trans same

/-- The equations of a square are read along a vertical curve, at one determination for each band, with the
estimates of their bands and small seams above the lower edges of the good collars.
Source: `03-separation.tex:91–147`; `04-calculus.tex:839–889`. -/
def ColumnReads (S : CoreSquare P) (R : PacketRequest m (n + q) k (Fin.append b u)) (M weight ε : ℝ)
    {Q : FreePath F} (G : AngularGeometry Q) (mark : Bool → Fin m → Tag) (sign : Bool) (t : ℝ) (p : ℝ → ComplexSpace (n + k) × ComplexSpace q) : Prop :=
  ∀ v, 0 < v → ∀ j, atHeight sign t v ∈ (G.room sign j).belowSide → ∀ c,
    ∃ r : RepresentativeAt ((S.core c).raw sign ⟨j.castSucc, 0⟩) (mark sign j) (stateInput (p v)),
      BandRead (S.core c) R M weight ε (fun l => Q.referenceLog (F.freeNode l) t) r ∧
      ((G.room sign j).good t - (G.room sign j).collarWidth t < v →
        BandSeam (S.core c) R (ε * Real.exp (-weight * Q.referenceLog j t)) mark r)

/-- The equations of one band along a curve. -/
def columnValue (P : OrdinaryImplicitProblem Tag F n q b u) (mark : Bool → Fin m → Tag) (sign : Bool) (p : ℝ → ComplexSpace (n + k) × ComplexSpace q)
    (j : Fin m) (v : ℝ) : ComplexSpace q := originalComparisonEquation P sign j (mark sign j) (p v)

section Column

variable {S : CoreSquare P} {R : PacketRequest m (n + q) k (Fin.append b u)} {M B C drop L ε : ℝ} {N : ℕ}
  {Q : FreePath F} {G : AngularGeometry Q} {mark : Bool → Fin m → Tag} {sign : Bool} {t : ℝ} {p : ℝ → ComplexSpace (n + k) × ComplexSpace q}
  {U : Set ℝ}

private theorem word_zero {K : PacketCore Tag F (n + q) (Fin.append b u)} {j : Fin m} {tag : Tag}
    {y : ComplexSpace ((n + q) + k)} (r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag y)
    {word : List (ComplexDerivativeSlot ((n + q) + k))} {l : Fin k} (first : EarliestFreeDerivative (F := F) word l)
    (early : F.freeNode l < j) :
    complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) y = 0 := by
  obtain ⟨imaginary, member⟩ := first.1
  exact Hilbert16.AnalyticOperations.complexIndependentJet_discarded_free (K.raw sign ⟨j.castSucc, 0⟩) _ _
    (K.raw_independent sign ⟨j.castSucc, 0⟩) r.representative word l imaginary member early r.contains

/-- On a band the equations along the curve are smooth and have bounded derivatives.
Source: `04-calculus.tex:588–605,856–869`. -/
theorem columnValue_jets (words : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ R.derivatives)
    (B1 : 1 ≤ B) (C0 : 0 ≤ C) (drop0 : 0 ≤ drop) (M0 : 0 ≤ M) (εM : ε ≤ M)
    (logs0 : ∀ j, 0 ≤ Q.referenceLog j t) (logOrder : ∀ i j, i ≤ j → Q.referenceLog j t ≤ Q.referenceLog i t)
    (reads : ColumnReads S R M (N * C + drop) ε G mark sign t p) (openU : IsOpen U) (smooth : ContDiffOn ℝ (⊤ : ℕ∞) p U)
    {v : ℝ} (v0 : 0 < v) (inside : v ∈ U) {j : Fin m} (band : atHeight sign t v ∈ (G.room sign j).belowSide)
    (curve : ColumnCurve F N B C (fun l => Q.referenceLog (F.freeNode l) t) j (stateInput ∘ p) v) :
    ContDiffAt ℝ N (columnValue P mark sign p j) v ∧
      ∀ s ≤ N, ‖residualCurveJet s (columnValue P mark sign p j) v‖ ≤ columnFactor ((n + q) + k) N * (B ^ N * M) := by
  choose r good _ using reads v v0 j band
  have at_ : ContDiffAt ℝ (⊤ : ℕ∞) p v := smooth.contDiffAt (openU.mem_nhds inside)
  have germ (c : Fin q) : (fun v => columnValue P mark sign p j v c) =ᶠ[𝓝 v]
      ((S.core c).raw sign ⟨j.castSucc, 0⟩).value (r c).representative ∘ (stateInput ∘ p) :=
    at_.continuousAt.eventually (S.comparison_germ (r c))
  have whole : ContDiffAt ℝ N (columnValue P mark sign p j) v := by
    refine contDiffAt_pi.mpr fun c => ?_
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (((S.core c).raw sign ⟨j.castSucc, 0⟩).value (r c).representative ∘ (stateInput ∘ p)) v :=
      ((((S.core c).raw sign ⟨j.castSucc, 0⟩).smooth _).contDiffAt
        ((((S.core c).raw sign ⟨j.castSucc, 0⟩).domain_open _).mem_nhds (r c).contains)).comp v
          (stateInput_contDiff.contDiffAt.comp v at_)
    exact (h.of_le (by exact_mod_cast le_top)).congr_of_eventuallyEq (germ c)
  refine ⟨whole, fun s low => ?_⟩
  have F0 := columnFactor_positive ((n + q) + k) N
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c => ?_
  rw [residualCurveJet_apply (whole.of_le (by exact_mod_cast low)) c]
  have same : realJet s (fun v => columnValue P mark sign p j v c) v =
      realJet s (((S.core c).raw sign ⟨j.castSucc, 0⟩).value (r c).representative ∘ (stateInput ∘ p)) v := by
    simpa only [realJet, ← iteratedDeriv_eq_iterate] using (germ c).iteratedDeriv_eq s
  rw [same]
  refine columnJet_le curve (fun l => logs0 _) (fun l l' h => logOrder _ _ h) B1 C0 M0 openU inside
    (stateInput_contDiff.comp_contDiffOn smooth) (((S.core c).raw sign ⟨j.castSucc, 0⟩).domain_open _) (r c).contains
    (((S.core c).raw sign ⟨j.castSucc, 0⟩).smooth _) (fun word short => ⟨(good c).ordinary word (words word short), fun l first =>
      ⟨fun kept => ?_, fun early => word_zero (r c) first early⟩⟩) low
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    (((good c).free word (words word short) l first kept).trans εM)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right drop0) (logs0 _)

/-- On a good collar the derivatives of the equations of two bands differ by a fixed power of the own scale.
Source: `04-calculus.tex:850–889`. -/
theorem columnValue_seam (words : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ R.derivatives)
    (B1 : 1 ≤ B) (C0 : 0 ≤ C) (drop0 : 0 ≤ drop) (ε0 : 0 ≤ ε)
    (logs0 : ∀ j, 0 ≤ Q.referenceLog j t) (logOrder : ∀ i j, i ≤ j → Q.referenceLog j t ≤ Q.referenceLog i t)
    (reads : ColumnReads S R M (N * C + drop) ε G mark sign t p) (openU : IsOpen U) (smooth : ContDiffOn ℝ (⊤ : ℕ∞) p U)
    {v : ℝ} (v0 : 0 < v) (inside : v ∈ U) {j j' : Fin m} (next : j'.val = j.val + 1)
    (collar : atHeight sign t v ∈ (G.room sign j).collar) (band : atHeight sign t v ∈ (G.room sign j).belowSide)
    (curve : ColumnCurve F N B C (fun l => Q.referenceLog (F.freeNode l) t) j (stateInput ∘ p) v) {s : ℕ} (low : s ≤ N) :
    ‖residualCurveJet s (columnValue P mark sign p j') v - residualCurveJet s (columnValue P mark sign p j) v‖ ≤
      columnFactor ((n + q) + k) N * (B ^ N * (ε * Real.exp (-drop * Q.referenceLog j t))) := by
  have last : j.val + 1 < m := next ▸ j'.isLt
  obtain rfl : j' = ⟨j.val + 1, last⟩ := Fin.ext next
  have high : (G.room sign j).good t - (G.room sign j).collarWidth t < v := by
    have h := (abs_lt.mp collar.2).1
    rw [atHeight_re, signedHeight_atHeight] at h
    linarith
  choose r good seam using reads v v0 j band
  choose r' close using fun c => (seam c high).next last
  have at_ : ContDiffAt ℝ (⊤ : ℕ∞) p v := smooth.contDiffAt (openU.mem_nhds inside)
  -- the two families of equations as composites
  have piece {i : Fin m} (ρ : ∀ c, RepresentativeAt ((S.core c).raw sign ⟨i.castSucc, 0⟩) (mark sign i) (stateInput (p v)))
      (c : Fin q) : (fun v => columnValue P mark sign p i v c) =ᶠ[𝓝 v]
        ((S.core c).raw sign ⟨i.castSucc, 0⟩).value (ρ c).representative ∘ (stateInput ∘ p) ∧
      ContDiffAt ℝ s (((S.core c).raw sign ⟨i.castSucc, 0⟩).value (ρ c).representative ∘ (stateInput ∘ p)) v := by
    refine ⟨at_.continuousAt.eventually (S.comparison_germ (ρ c)), ?_⟩
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (((S.core c).raw sign ⟨i.castSucc, 0⟩).value (ρ c).representative ∘ (stateInput ∘ p)) v :=
      ((((S.core c).raw sign ⟨i.castSucc, 0⟩).smooth _).contDiffAt
        ((((S.core c).raw sign ⟨i.castSucc, 0⟩).domain_open _).mem_nhds (ρ c).contains)).comp v
          (stateInput_contDiff.contDiffAt.comp v at_)
    exact h.of_le (by exact_mod_cast le_top)
  have smoothOf {i : Fin m}
      (ρ : ∀ c, RepresentativeAt ((S.core c).raw sign ⟨i.castSucc, 0⟩) (mark sign i) (stateInput (p v))) :
      ContDiffAt ℝ s (columnValue P mark sign p i) v :=
    contDiffAt_pi.mpr fun c => (piece ρ c).2.congr_of_eventuallyEq (piece ρ c).1
  have F0 := columnFactor_positive ((n + q) + k) N
  have f0 := logs0 j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c => ?_
  rw [Pi.sub_apply, residualCurveJet_apply (smoothOf r') c, residualCurveJet_apply (smoothOf r) c, norm_sub_rev]
  let f := ((S.core c).raw sign ⟨j.castSucc, 0⟩).value (r c).representative
  let f' := ((S.core c).raw sign ⟨(⟨j.val + 1, last⟩ : Fin m).castSucc, 0⟩).value (r' c).representative
  let V := ((S.core c).raw sign ⟨j.castSucc, 0⟩).domain (r c).representative ∩
    ((S.core c).raw sign ⟨(⟨j.val + 1, last⟩ : Fin m).castSucc, 0⟩).domain (r' c).representative
  have openV : IsOpen V := (((S.core c).raw sign _).domain_open _).inter (((S.core c).raw sign _).domain_open _)
  have place : stateInput (p v) ∈ V := ⟨(r c).contains, (r' c).contains⟩
  have fs : ContDiffOn ℝ (⊤ : ℕ∞) f V := (((S.core c).raw sign _).smooth _).mono inter_subset_left
  have fs' : ContDiffOn ℝ (⊤ : ℕ∞) f' V := (((S.core c).raw sign _).smooth _).mono inter_subset_right
  have turn : realJet s (fun v => columnValue P mark sign p j v c) v -
      realJet s (fun v => columnValue P mark sign p ⟨j.val + 1, last⟩ v c) v =
        realJet s ((fun y => f y - f' y) ∘ (stateInput ∘ p)) v := by
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    rw [(piece r c).1.iteratedDeriv_eq s, (piece r' c).1.iteratedDeriv_eq s]
    exact (iteratedDeriv_fun_sub (piece r c).2 (piece r' c).2).symm
  rw [turn]
  refine columnJet_le curve (fun l => logs0 _) (fun l l' h => logOrder _ _ h) B1 C0 (by positivity) openU inside
    (stateInput_contDiff.comp_contDiffOn smooth) openV place (fs.sub fs') (fun word short => ?_) low
  have expand : complexIndependentJet word (fun y => f y - f' y) (stateInput (p v)) =
      complexIndependentJet word f (stateInput (p v)) - complexIndependentJet word f' (stateInput (p v)) :=
    Hilbert16.PacketCalculus.independentJet_sub openV fs fs' word place
  have small := close c word (words word short)
  simp only [Function.comp_apply]
  rw [expand]
  refine ⟨fun _ => small.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ε0), fun l first => ⟨fun kept => ?_, fun early => ?_⟩⟩
  · have : 0 ≤ (N : ℝ) * C * Q.referenceLog j t := by positivity
    nlinarith
  · have order : Q.referenceLog (F.freeNode l) t ≤ Q.referenceLog j t := logOrder _ _ kept
    calc
      _ ≤ Real.exp ((N : ℝ) * C * Q.referenceLog j t) * (ε * Real.exp (-(N * C + drop) * Q.referenceLog j t)) :=
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left order (by positivity))) small (norm_nonneg _) (Real.exp_nonneg _)
      _ = ε * Real.exp (-drop * Q.referenceLog j t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  · rw [word_zero (r c) first early,
      word_zero (r' c) first (early.trans (Fin.lt_def.mpr (Nat.lt_succ_self _))), sub_zero]

/-- A square is small along a curve which solves its first equations at the real axis to a finite order.
Source: `02-flags.tex:581–634`; `04-calculus.tex:835–889`. -/
theorem columnResidual_le (N0 : 0 < N)
    (words : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ R.derivatives)
    (B1 : 1 ≤ B) (C0 : 0 ≤ C) (drop0 : 0 ≤ drop) (M0 : 0 ≤ M) (ε0 : 0 ≤ ε) (εM : ε ≤ M) (L0 : 0 ≤ L)
    (logs0 : ∀ j, 0 ≤ Q.referenceLog j t) (logOrder : ∀ i j, i ≤ j → Q.referenceLog j t ≤ Q.referenceLog i t)
    (reads : ColumnReads S R M (N * C + drop) ε G mark sign t p) (openU : IsOpen U) (smooth : ContDiffOn ℝ (⊤ : ℕ∞) p U)
    (inside : ∀ v, 0 < v → ∀ j, atHeight sign t v ∈ (G.room sign j).belowSide → v ∈ U)
    (curve : ∀ v, 0 < v → ∀ j, atHeight sign t v ∈ (G.room sign j).belowSide →
      ColumnCurve F N B C (fun l => Q.referenceLog (F.freeNode l) t) j (stateInput ∘ p) v)
    (height : ∀ j v, atHeight sign t v ∈ (G.room sign j).collar → ∀ a ≤ N,
      Real.exp (-drop * Q.referenceLog j t) ≤ L * v ^ a)
    {first : Fin m} (first0 : first.val = 0) (start : ContDiffAt ℝ N (columnValue P mark sign p first) 0)
    (zero : ∀ a < N, residualCurveJet a (columnValue P mark sign p first) 0 = 0)
    {band : Fin m} {v : ℝ} (v0 : 0 < v) (target : atHeight sign t v ∈ (G.room sign band).belowSide) :
    ‖originalComparisonEquation P sign band (mark sign band) (p v)‖ ≤
      (columnFactor ((n + q) + k) N * (B ^ N * M) / (N.factorial : ℝ) +
        (band.val * N : ℕ) * (columnFactor ((n + q) + k) N * (B ^ N * (ε * L)))) * v ^ N := by
  obtain ⟨cut, cut0, ordered, joins, covered, sample⟩ := exists_verticalResidualCuts G sign band v0 target
  let value (a : Fin (band.val + 1)) := columnValue P mark sign p (residualBand band a)
  let H := columnFactor ((n + q) + k) N * (B ^ N * M)
  have F0 := columnFactor_positive ((n + q) + k) N
  have H0 : 0 ≤ H := by dsimp only [H]; positivity
  have positive (a : ℕ) (low : a ≤ band.val) : 0 < cut (a + 1) := by
    induction a with
    | zero => rw [← cut0]; exact ordered 0 low
    | succ a ih => exact (ih (by omega)).trans (ordered (a + 1) low)
  have nonneg (a : Fin (band.val + 1)) : 0 ≤ cut a.val := by
    rcases Nat.eq_zero_or_pos a.val with h | h
    · rw [h, cut0]
    · have := positive (a.val - 1) (by have := a.isLt; omega)
      rw [Nat.sub_add_cancel h] at this
      exact this.le
  have firstBand (a : Fin (band.val + 1)) (h : a.val = 0) : residualBand band a = first := Fin.ext (h.trans first0.symm)
  have interior (a : Fin (band.val + 1)) (s : ℝ) (s0 : 0 < s) (hs : s ∈ Icc (cut a.val) (cut (a.val + 1))) :=
    columnValue_jets words B1 C0 drop0 M0 εM logs0 logOrder reads openU smooth s0 (inside s s0 _ (covered a s hs))
      (covered a s hs) (curve s s0 _ (covered a s hs))
  have origin (a : Fin (band.val + 1)) (hs : (0 : ℝ) ∈ Icc (cut a.val) (cut (a.val + 1))) : a.val = 0 := by
    by_contra h
    have := positive (a.val - 1) (by have := a.isLt; omega)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] at this
    exact absurd hs.1 (not_le.mpr this)
  have pieces (a : Fin (band.val + 1)) (s : ℝ) (hs : s ∈ Icc (cut a.val) (cut (a.val + 1))) :
      ContDiffAt ℝ N (value a) s := by
    rcases ((nonneg a).trans hs.1).eq_or_lt with h | h
    · subst h
      dsimp only [value]
      rw [firstBand a (origin a hs)]
      exact start
    · exact (interior a s h hs).1
  let room (a : Fin (band.val + 1)) := ⋃ W : {W : Set ℝ // IsOpen W ∧ ContDiffOn ℝ N (value a) W}, W.val
  have around (a : Fin (band.val + 1)) (s : ℝ) (hs : s ∈ Icc (cut a.val) (cut (a.val + 1))) :
      ∃ W : Set ℝ, IsOpen W ∧ s ∈ W ∧ ContDiffOn ℝ N (value a) W := by
    obtain ⟨W, near, jets⟩ := (pieces a s hs).contDiffOn (m := N) le_rfl (by simp)
    obtain ⟨V, sub, openV, sV⟩ := _root_.mem_nhds_iff.mp near
    exact ⟨V, openV, sV, jets.mono sub⟩
  have highest (a : Fin (band.val + 1)) (s : ℝ) (hs : s ∈ Icc (cut a.val) (cut (a.val + 1))) :
      ‖residualCurveJet N (value a) s‖ ≤ H := by
    rcases ((nonneg a).trans hs.1).eq_or_lt with h | h
    · subst h
      obtain ⟨W, openW, hit, jets⟩ := around a 0 hs
      have continuous : ContinuousAt (residualCurveJet N (value a)) 0 := by
        have h := (jets.continuousOn_iteratedDerivWithin le_rfl openW.uniqueDiffOn).continuousAt (openW.mem_nhds hit)
        refine h.congr ?_
        filter_upwards [openW.mem_nhds hit] with x hx
        rw [iteratedDerivWithin_of_isOpen openW hx, residualCurveJet, iteratedDeriv_eq_iterate]
      have near : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖residualCurveJet N (value a) x‖ ≤ H := by
        have top : 0 < cut (a.val + 1) := positive a.val (Nat.lt_succ_iff.mp a.isLt)
        filter_upwards [Ioo_mem_nhdsGT top] with x hx
        have bottom : cut a.val = 0 := by rw [origin a hs, cut0]
        exact (interior a x hx.1 ⟨bottom.le.trans hx.1.le, hx.2.le⟩).2 N le_rfl
      exact le_of_tendsto ((continuous.norm).tendsto.mono_left nhdsWithin_le_nhds) near
    · exact (interior a s h hs).2 N le_rfl
  let D : PiecewiseTaylorData q band.val N := {
    order_positive := N0
    cut := cut
    starts_zero := cut0
    ordered := ordered
    residual := value
    room := room
    room_open := fun a => isOpen_iUnion fun W => W.property.1
    interval_room := fun a s hs => by
      obtain ⟨W, openW, hit, jets⟩ := around a s hs
      exact mem_iUnion.mpr ⟨⟨W, openW, jets⟩, hit⟩
    smooth := fun a s hs => by
      obtain ⟨W, hW⟩ := mem_iUnion.mp hs
      exact (W.property.2.contDiffAt (W.property.1.mem_nhds hW)).contDiffWithinAt
    initial_zero := fun a ha => by
      change residualCurveJet a (columnValue P mark sign p (residualBand band 0)) 0 = 0
      rw [firstBand 0 rfl]
      exact zero a ha
    constant := H
    constant_nonnegative := H0
    highest_bound := highest }
  have bound := (Packages.piecewise_taylor_residual_proof D).power_bound
    (columnFactor ((n + q) + k) N * (B ^ N * (ε * L))) (by positivity) (fun s a ha => by
      let j := residualBand band s.castSucc
      let j' := residualBand band s.succ
      let x := cut (s.val + 1)
      have x0 : 0 < x := positive s.val s.isLt.le
      have below := covered s.castSucc x ⟨(ordered s.val s.isLt.le).le, le_rfl⟩
      have seam := columnValue_seam (j' := j') (s := a) words B1 C0 drop0 ε0 logs0 logOrder reads openU smooth x0
        (inside x x0 _ below) rfl (joins s) below (curve x x0 _ below) ha.le
      refine seam.trans ?_
      have paid := height j x (joins s) (N - a) (Nat.sub_le N a)
      calc
        _ ≤ columnFactor ((n + q) + k) N * (B ^ N * (ε * (L * x ^ (N - a)))) := by gcongr
        _ = _ := by ring) (Fin.last band.val) v sample
  exact bound

end Column

#print axioms columnValue_jets
#print axioms columnValue_seam
#print axioms columnResidual_le

end Hilbert16.CleanRoom
