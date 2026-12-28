import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldDemands
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.OldTransitions
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetGrowth
import Hilbert16.CleanRoom.Calculus.SolvedGrowth
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.Retest.PrefixSupport
/-! # The reads of one place of the graph

At a point of the graph the old raw functions are read by representatives at the erased determinations. When they are
bounded there with their defects, a sheet is good for the growth of the solved raw functions. When they are bounded along the
segment between two adjacent sheets, and old transitions are bounded on the inner one, the node has the estimates of an
answered request.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,943–1017`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} {sign : Bool}

/-- A sheet is served when the old raw functions at the labels are bounded on it. Source: `04-calculus.tex:59–71,95–127`. -/
theorem sheetServed_of_bounds {p : Fin (m + 1)} {L : G.Lift} {y : ComplexSpace (n + k)} {t : Finset (OldItem m q)} {N : ℕ}
    {c C size mass scale mass' : ℝ} (s : VectorRepresentativeAt (G.atDepth sign p) L y)
    (solves : ∀ r, ∀ᶠ y in 𝓝 y, Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := p) (.equation r) 0
      (.full (G.erase L)) ((G.atDepth sign p).graphInput s.representative y) = 0)
    (regular : c ≤ ‖zeroJacobian symbols A sign p (.full (G.erase L)) ((G.atDepth sign p).graphInput s.representative y)‖)
    (jets : ∀ l sl, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
      ‖complexIndependentJet w (slotD sl fun y => (G.atDepth sign p).graphInput s.representative y l) y‖ ≤ C)
    (raws : ∀ a ν, OldItem.raw a ν ∈ t → Source.At p.val a → ν ∈ readLabels symbols A clean sign a p.val →
      LiftedBound ((sourceAtlas symbols A a).raw sign ⟨p, prefixOf p ν⟩) (G.erase L)
        ((G.atDepth sign p).graphInput s.representative y) N size mass)
    (far : (N : ℝ) ≤ scale) (hC : C ≤ Real.exp (scale / (N + 1))) (hs : size ≤ Real.exp (scale / (N + 1)))
    (pos : 0 < mass') (hm : mass ≤ mass') : SheetServed symbols A clean c t N scale mass' sign p L y := by
  have one : 1 ≤ Real.exp (scale / (N + 1)) :=
    Real.one_le_exp (div_nonneg ((Nat.cast_nonneg N).trans far) (by positivity))
  refine ⟨s, sheetPoint_exact symbols A s pos solves regular, far, fun l sl w hw => (jets l sl w hw).trans hC,
    fun a ν ha at' hν => (raws a ν ha at' hν).reading.1, fun a ν ha at' hν w hw =>
      (((raws a ν ha at' hν).reading.2 w hw).1).trans hs, fun a ν ha at' hν l w hw => ?_⟩
  exact ((((raws a ν ha at' hν).reading.2 w hw).2 l).trans hm).trans (le_mul_of_one_le_right pos.le one)

variable {j : Fin m}

theorem ofPrefix_of_cut {p : Fin (m + 1)} {ν : FlagExponent m} (h : cut p.val ν = ν) : ofPrefix p (prefixOf p ν) = ν :=
  (ofPrefix_prefixOf p ν).trans h

/-- An old transition which is bounded on the inner sheet, at its read terms. Source: `04-calculus.tex:95–109,280–306,494–537`. -/
theorem transition_read (g : GraphNode G sign j) {s : Source m q} {ν : FlagExponent m} {β M : ℝ} {N : ℕ}
    (reached : ν ∈ readLabels symbols A clean sign s j.val)
    (T : PrefixTruncation (sourceAtlas symbols A s).tree sign j (prefixOf j.castSucc ν) β)
    (small : ∀ a ∈ T.terms, a < max 0 β + 1)
    (parent : RepresentativeAt ((sourceAtlas symbols A s).raw sign ⟨j.castSucc, prefixOf j.castSucc ν⟩) (G.erase g.lift)
      ((g.toNode symbols A).inner g.point))
    (child : ∀ a : readTerms clean s (prefixOf j.castSucc ν) T.terms, RepresentativeAt ((sourceAtlas symbols A s).raw sign
      (PacketLabel.child j (prefixOf j.castSucc ν) a.val)) (G.erase g.nextLift) ((g.toNode symbols A).inner g.point))
    (log : RepresentativeAt (S.context.logarithm sign j j) (G.erase g.lift) ((g.toNode symbols A).inner g.point))
    (bound : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      ‖complexIndependentJet w (fun y => ((sourceAtlas symbols A s).raw sign ⟨j.castSucc, prefixOf j.castSucc ν⟩).value
          parent.representative y -
        ∑ a : readTerms clean s (prefixOf j.castSucc ν) T.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp ((S.context.logarithm sign j j).value log.representative y)) *
            ((sourceAtlas symbols A s).raw sign (PacketLabel.child j (prefixOf j.castSucc ν) a.val)).value
              (child a).representative y) ((g.toNode symbols A).inner g.point)‖ ≤ M) :
    ∃ T' : Finset ℝ, (g.toNode symbols A).Between clean s ν β (max 0 β + 1) T' ∧
      SmoothAt ((g.toNode symbols A).cutRemainder s ν T') ((g.toNode symbols A).inner g.point) ∧
      ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
        ‖complexIndependentJet w ((g.toNode symbols A).cutRemainder s ν T') ((g.toNode symbols A).inner g.point)‖ ≤ M := by
  have same : ofPrefix j.castSucc (prefixOf j.castSucc ν) = ν := ofPrefix_of_cut reached.1.1
  have between := read_between (clean := clean) (B' := max 0 β + 1) (by rw [same]; exact reached) T small (g.toNode symbols A)
  have near := representative_remainder (symbols := symbols) (A := A) g s (prefixOf j.castSucc ν)
    (readTerms clean s (prefixOf j.castSucc ν) T.terms) parent child log rfl
  rw [same] at between near
  refine ⟨_, between, ?_, fun w hw => ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ near.symm
    refine ContDiffAt.sub (LiftedBound.smooth_value _ parent) (ContDiffAt.sum fun a _ => ContDiffAt.mul ?_
      (LiftedBound.smooth_value _ (child a)))
    exact SmoothAt.cexp (contDiffAt_const.mul (SmoothAt.cexp (LiftedBound.smooth_value _ log)))
  · rw [← (jet_germ w near).eq_of_nhds]
    exact bound w hw

/-- The estimates of a node from bounds in representatives. Source: `04-calculus.tex:46–77,95–127,280–306,943–1017`. -/
theorem estimates_of_bounds (g : GraphNode G sign j) {N : ℕ} {δ a β p c K : ℝ} {Y Z : Finset (Source m q × FlagExponent m)}
    (outer : ∀ l s, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
      ‖complexIndependentJet w (slotD s fun y => (G.atDepth sign j.succ).graphInput g.outer.representative y l) g.point‖ ≤ K)
    (step : ∀ r, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
      ‖complexIndependentJet w ((g.toNode symbols A).step r) g.point‖ ≤ K * Real.exp (-p * (g.toNode symbols A).scale))
    (rate : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      ‖complexIndependentJet w (g.toNode symbols A).rate ((g.toNode symbols A).inner g.point)‖ ≤
        K * Real.exp (δ * (g.toNode symbols A).scale))
    (raws : ∀ x ∈ Y, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A clean sign x.1 (j.val + 1) → ∀ t ∈ Icc (0 : ℝ) 1,
      LiftedBound ((sourceAtlas symbols A x.1).raw sign ⟨j.succ, prefixOf j.succ x.2⟩) (G.erase g.nextLift)
        ((g.toNode symbols A).between t g.point) N (K * Real.exp (δ * (g.toNode symbols A).scale))
        (K * Real.exp (-a * (g.toNode symbols A).scale)))
    (transitions : ∀ x ∈ Z, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A clean sign x.1 j.val →
      ∃ T : Finset ℝ, (g.toNode symbols A).Between clean x.1 x.2 β (max 0 β + 1) T ∧
        SmoothAt ((g.toNode symbols A).cutRemainder x.1 x.2 T) ((g.toNode symbols A).inner g.point) ∧
        ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
          ‖complexIndependentJet w ((g.toNode symbols A).cutRemainder x.1 x.2 T) ((g.toNode symbols A).inner g.point)‖ ≤
            K * Real.exp (-β * (g.toNode symbols A).scale))
    (inner_regular : c ≤ ‖zeroJacobian symbols A sign j.castSucc (.full (G.erase g.lift)) ((g.toNode symbols A).inner g.point)‖)
    (outer_regular : ∀ t ∈ Icc (0 : ℝ) 1,
      c ≤ ‖zeroJacobian symbols A sign j.succ (.full (G.erase g.nextLift)) ((g.toNode symbols A).between t g.point)‖) :
    (g.toNode symbols A).Estimates clean N δ a β p c K Y Z where
  outer_smooth l := contDiffAt_pi.mp (((G.atDepth sign j.succ).graphInput_smooth g.outer.representative).contDiffAt
    (((G.atDepth sign j.succ).domain_open _).mem_nhds g.outer.contains)) l
  outer := outer
  step_smooth r := by
    refine ContDiffAt.sub ?_ ?_
    · exact contDiffAt_pi.mp (((G.atDepth sign j.castSucc).smooth g.inner.representative).contDiffAt
        (((G.atDepth sign j.castSucc).domain_open _).mem_nhds g.inner.contains)) r
    · exact contDiffAt_pi.mp (((G.atDepth sign j.succ).smooth g.outer.representative).contDiffAt
        (((G.atDepth sign j.succ).domain_open _).mem_nhds g.outer.contains)) r
  step := step
  rate_smooth := by
    rw [show (g.toNode symbols A).inner (g.toNode symbols A).point =
      (G.atDepth sign j.castSucc).graphInput g.inner.representative g.point by rw [GraphNode.toNode_inner]; rfl]
    exact SmoothAt.cexp (LiftedBound.smooth_value _ g.log)
  rate := rate
  raw_smooth x hx at' hν t ht := (raws x hx at' hν t ht).reading.1
  raw x hx at' hν t ht w hw := ((raws x hx at' hν t ht).reading.2 w hw).1
  anti x hx at' hν r t ht w hw := ((raws x hx at' hν t ht).reading.2 w hw).2 _
  transition := transitions
  inner_regular := inner_regular
  outer_regular := outer_regular

#print axioms sheetServed_of_bounds
#print axioms transition_read
#print axioms estimates_of_bounds

end Hilbert16.CleanRoom.Series
