import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledGrowthExponents
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SheetGrowth
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedNode
/-! # Growth and defects of the raw functions of the solved core at one sheet

Over an input lies a sheet of the graph at the depth of a label. When the old raw functions at finitely many labels have
derivatives below a small power of a scale at the point of the sheet, and defects below a mass times this power, every
representative of the raw function of the solved core has there derivatives below the exponential of the scale, and defects
below the mass times this exponential. The labels depend on the label of the solved core alone; the number of old
derivatives follows the number of new ones.
Source: `03-separation.tex:91–112`; `04-calculus.tex:59–71,95–127,905–1004,1018–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open scoped Topology

/-! ### Defects and derivatives -/

section Commute

variable {d : ℕ}

theorem wirtBar_slotD {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (c : Fin d) (s : ComplexDerivativeSlot d) :
    wirtBar c (slotD s f) =ᶠ[𝓝 x] slotD s (wirtBar c f) := by
  have two := slotD_combination (h.slotD (c, false)) (h.slotD (c, true)) (1 / 2) Complex.I s
  unfold wirtBar
  filter_upwards [two, slotD_comm h (c, false) s, slotD_comm h (c, true) s] with y h1 h2 h3
  rw [h1, h2, h3]

theorem wirtBar_jet {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (c : Fin d)
    (w : List (ComplexDerivativeSlot d)) :
    wirtBar c (complexIndependentJet w f) =ᶠ[𝓝 x] complexIndependentJet w (wirtBar c f) := by
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons s w ih =>
    rw [jet_cons, jet_cons]
    exact (wirtBar_slotD (h.jet_SheetGrowth w) c s).trans (slotD_congr ih s)

/-- The independent defect of a derivative is the derivative of the anti-Cauchy–Riemann derivative. -/
theorem independent_defect {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (c : Fin d)
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet ((c, true) :: w) f x - Complex.I * complexIndependentJet ((c, false) :: w) f x =
      -2 * Complex.I * complexIndependentJet w (wirtBar c f) x := by
  rw [← (wirtBar_jet h c w).eq_of_nhds, jet_cons, jet_cons]
  simp only [wirtBar]
  linear_combination (slotD (c, true) (complexIndependentJet w f) x) * Complex.I_sq

theorem slotD_coordinate (i : Fin d) (s : ComplexDerivativeSlot d) :
    slotD s (fun y : ComplexSpace d => y i) = fun _ => (Pi.single s.1 (if s.2 then Complex.I else 1) : ComplexSpace d) i := by
  funext y
  exact congrArg (fun D : ComplexSpace d →L[ℝ] ℂ => D (Pi.single s.1 (if s.2 then Complex.I else 1)))
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) i).fderiv

theorem wirtBar_coordinate (c i : Fin d) : wirtBar c (fun y : ComplexSpace d => y i) = 0 := by
  funext y
  simp only [wirtBar, slotD_coordinate, Pi.zero_apply]
  by_cases h : i = c
  · subst h
    simp only [Pi.single_eq_same, if_true, Bool.false_eq_true, if_false]
    linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · simp only [Pi.single_eq_of_ne h]
    ring

end Commute

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)

/-! ### A sheet of the graph as a point -/

variable {sign : Bool} {p : Fin (m + 1)} {L : G.Lift} {y : ComplexSpace (n + k)}

/-- A sheet of the graph over an input, with all old representatives at its erased determination.
Source: `04-calculus.tex:905–977`. -/
def sheetPoint (s : VectorRepresentativeAt (G.atDepth sign p) L y) (scale mass : ℝ) : SheetPoint symbols A sign p where
  scale := scale
  mass := mass
  point := y
  sheet := (G.atDepth sign p).graphInput s.representative
  read := .full (G.erase L)

/-- A sheet which solves the equations of its depth at a regular point. -/
theorem sheetPoint_exact (s : VectorRepresentativeAt (G.atDepth sign p) L y) {scale mass c : ℝ} (mass0 : 0 < mass)
    (equation : ∀ r, ∀ᶠ y in 𝓝 y, Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := p) (.equation r) 0
      (.full (G.erase L)) ((G.atDepth sign p).graphInput s.representative y) = 0)
    (regular : c ≤ ‖zeroJacobian symbols A sign p (.full (G.erase L)) ((G.atDepth sign p).graphInput s.representative y)‖) :
    (sheetPoint symbols A s scale mass).Exact c where
  mass_pos := mass0
  smooth l := (contDiffAt_pi.mp (((G.atDepth sign p).graphInput_smooth s.representative).contDiffAt
    (((G.atDepth sign p).domain_open _).mem_nhds s.contains))) l
  base l away c := by
    have coordinate : ∀ i : Fin (n + k), (∀ y, (G.atDepth sign p).graphInput s.representative y l = y i) →
        ∀ᶠ y in 𝓝 y, wirtBar c (fun y => (G.atDepth sign p).graphInput s.representative y l) y = 0 := fun i same =>
      Eventually.of_forall fun y => by
        rw [show (fun y => (G.atDepth sign p).graphInput s.representative y l) = fun y => y i from funext same,
          wirtBar_coordinate]
        rfl
    revert away coordinate
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · intro _ coordinate
        refine coordinate (Fin.castAdd k l) fun y => ?_
        simp only [LiftedVectorFunction.graphInput, ordinaryGraphInput, Fin.append_left]
      · intro away _
        exact (away l rfl).elim
    · intro _ coordinate
      refine coordinate (Fin.natAdd n l) fun y => ?_
      simp only [LiftedVectorFunction.graphInput, ordinaryGraphInput, Fin.append_right]
  equation := equation
  regular := regular

/-- Over an input there is a sheet of the graph at a determination which solves the equations at a regular point, and the old
raw functions at some labels are good there. Source: `04-calculus.tex:46–77,95–127,943–977`. -/
def SheetServed (c : ℝ) (t : Finset (OldItem m q)) (N : ℕ) (scale mass : ℝ) (sign : Bool) (p : Fin (m + 1)) (L : G.Lift)
    (y : ComplexSpace (n + k)) : Prop :=
  ∃ s : VectorRepresentativeAt (G.atDepth sign p) L y, (sheetPoint symbols A s scale mass).Exact c ∧
    (sheetPoint symbols A s scale mass).Good clean t N

variable {symbols A clean} in
theorem SheetServed.mono {c : ℝ} {t t' : Finset (OldItem m q)} {N N' : ℕ} {scale mass : ℝ}
    (h : SheetServed symbols A clean c t N scale mass sign p L y) (sub : t' ⊆ t) (le : N' ≤ N) :
    SheetServed symbols A clean c t' N' scale mass sign p L y := by
  obtain ⟨s, exact, good⟩ := h
  exact ⟨s, exact, good.mono exact.mass_pos sub le⟩

variable (hA : clean = true → A.tree.array.IsPositive)

/-- Finitely many old labels, and then for every number of derivatives a number of derivatives at them, bound a raw function of
the solved core, with its defects, at every served point. Source: `03-separation.tex:91–112`; `04-calculus.tex:59–71,95–127,1018–1105`. -/
theorem solved_growth {c : ℝ} (c0 : 0 < c) (sign : Bool) (x : PacketLabel m) :
    let t := growthExponents symbols A clean c0 sign x
    ∀ N, ∃ N', ∀ (L : G.Lift) (y : ComplexSpace (n + k)) (scale mass : ℝ),
      SheetServed symbols A clean c t N' scale mass sign x.1 L y →
      ∀ r : RepresentativeAt ((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)) L y,
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          ‖complexIndependentJet w (((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)).value r.representative) y‖ ≤
              Real.exp scale ∧
            ∀ i, ‖complexIndependentJet w (wirtBar i
              (((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)).value r.representative)) y‖ ≤
                mass * Real.exp scale := by
  intro t N
  have h := growthExponents_bounds symbols A clean c0 sign x
  obtain ⟨N', bounds⟩ := h N
  refine ⟨N', fun L y scale mass served r w hw => ?_⟩
  obtain ⟨s, exact, good⟩ := served
  obtain ⟨_, all⟩ := bounds _ exact good
  obtain ⟨size, defect⟩ := all w hw
  have regular : zeroJacobian symbols A sign x.1 (.full (G.erase L)) ((G.atDepth sign x.1).graphInput s.representative y) ≠ 0 :=
    fun z => by
      have := exact.regular
      change c ≤ ‖zeroJacobian symbols A sign x.1 (.full (G.erase L)) ((G.atDepth sign x.1).graphInput s.representative y)‖ at this
      rw [z, norm_zero] at this
      exact absurd this (not_le.mpr c0)
  have germ := solvedRaw_germ symbols A clean hA r s regular
  refine ⟨?_, fun i => ?_⟩
  · rw [(jet_congr germ w).eq_of_nhds]
    exact size
  · rw [(jet_congr (wirtBar_congr germ i) w).eq_of_nhds]
    exact defect i

/-- The derivatives and the independent defects of an evaluated raw function of the solved core, also when it is cut to an open
set. Source: `03-separation.tex:149–205`; `04-calculus.tex:59–71,95–127,1018–1105`. -/
theorem evaluated_growth {c : ℝ} (c0 : 0 < c) (sign : Bool) (x : PacketLabel m) :
    let t := growthExponents symbols A clean c0 sign x
    ∀ N, ∃ N', ∀ (g : LiftedFunction G.Lift (n + k)) (U : Set (ComplexSpace (n + k))) (hU : IsOpen U),
      g = liftedCut ((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)) U hU →
      ∀ (D : Set ℂ) (input : ℂ → ComplexSpace (n + k)) (V : LiftedEvaluation g D input) (z : ℂ), z ∈ D → ∀ (scale mass : ℝ),
        SheetServed symbols A clean c t N' scale mass sign x.1 V.lift (input z) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp scale ∧
          ∀ i, ‖liftedDefect V w (.independent i) z‖ ≤ 2 * (mass * Real.exp scale) := by
  intro t N
  have h := solved_growth symbols A clean hA (G := G) c0 sign x
  obtain ⟨N', bounds⟩ := h N
  refine ⟨N', fun g U hU same D input V z hz scale mass served w hw => ?_⟩
  subst same
  obtain ⟨W, r, _, zW, tag, read⟩ := V.locally_represented z hz
  obtain ⟨dom, jets⟩ := read z ⟨zW, hz⟩
  have all := bounds V.lift (input z) scale mass served ⟨r, dom.1, tag⟩ w hw
  have smooth : SmoothAt (((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)).value r) (input z) :=
    (((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)).smooth r).contDiffAt
      ((((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)).domain_open r).mem_nhds dom.1)
  refine ⟨?_, fun i => ?_⟩
  · rw [jets w]
    exact all.1
  · change ‖V.jet ((i, true) :: w) z - Complex.I * V.jet ((i, false) :: w) z‖ ≤ _
    rw [jets, jets]
    refine (congrArg norm (independent_defect smooth i w)).trans_le ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (all.2 i) zero_le_two

#print axioms solved_growth
#print axioms evaluated_growth

end Hilbert16.CleanRoom.Series
