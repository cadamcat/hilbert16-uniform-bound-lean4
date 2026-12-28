import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotedExit
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.PromotionNumericalExit
import Hilbert16.CleanRoom.Tools.PromotionTaylorTerms
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.UnboundedCenterLine
import Hilbert16.CleanRoom.Tools.UnboundedLineBounds
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse Taylor limit at the original physical hits

The projected center and its physical hit lie on one coordinate
line. If the center scale is negligible compared with the transverse
value, only the top Taylor term survives on a fixed-sign selection.
Source: `05-elimination.tex:750–769,818–869`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z : Endpoint source}

/-- Read the leading transverse coefficient on the original physical
sequence before constructing any promoted coordinates. -/
theorem projected.transverse_physical_limit_along {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (projection : projected X i p Z j l s w) (high : 1 < p)
    (θ : NumericalWidth) (absWidth : ∀ a, θ.value a = |w a|)
    (t : ℕ → ℕ) (ht : StrictMono t) (σ : ℕ → ℝ) (nonneg : ∀ a, 0 ≤ σ a)
    (ratio : Tendsto (fun a => σ a / θ.value (t a)) atTop (𝓝 0))
    {C : ℝ} (hC : 1 ≤ C) (center : ∀ᶠ a in atTop, |Z.samples j (t a)| ≤ C * σ a ^ (2*l)) :
    ∃ (v : ℕ → ℕ), StrictMono v ∧
      ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero) (c : ℝ), c ≠ 0 ∧
        Tendsto (fun a => (X.samples i (s (t (v a))) / X.leadingSize i nz (s (t (v a)))) /
          θ.value (t (v a)) ^ p) atTop (𝓝 c) := by
  have hl := projection.2.2.2.1
  have multiple := projection.2.2.2.2.1
  apply Reached.elim projection.center_line
  intro Y data
  obtain ⟨z,prior,nz,axisH,physical,read,centerRead,agree,gap⟩ := data
  let x := Y.inputAt Z prior ∘ Z.anchors.point
  let y := Y.anchors.point ∘ Y.indexAt Z prior
  let h (a : ℕ) := y a (Fin.castAdd Y.k z) - x a (Fin.castAdd Y.k z)
  obtain ⟨hit, small, K, room⟩ := prior.physical_line_bounds z agree p
  have physicalHit (a : ℕ) : coordinateLine (Fin.castAdd Y.k z) (x a) 1 (h a) = y a := hit a
  have admissible : ∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain :=
    Eventually.of_forall fun a => prior.inside _ (Z.anchors.admissible a)
  obtain ⟨g,hg,top⟩ := axisH.2.2.1.top_jet_tracking prior.tracks_anchors admissible
  obtain ⟨N, window⟩ := eventually_atTop.mp (ht.tendsto_atTop.eventually room)
  let shift (a : ℕ) := a + N
  have strictShift : StrictMono shift := fun _ _ lt => Nat.add_lt_add_right lt _
  have wne (a : ℕ) : w (t (shift a)) ≠ 0 := by
    have pos := θ.positive (t (shift a))
    rw [absWidth] at pos
    exact abs_pos.mp pos
  obtain ⟨pick,hpick,u,hu,sign⟩ := signed_absolute_selection (fun a => w (t (shift a))) wne
  let cut := shift ∘ pick
  have strictCut := strictShift.comp hpick
  let v := t ∘ cut
  have hv := ht.comp strictCut
  have readWindow (a : ℕ) := window (cut a) (Nat.le_add_left N (pick a))
  have input : Tendsto (fun a => ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (coordinateLine (Fin.castAdd Y.k z) (x (v a)) 1 (h (v a))) /
        θ.value (v a)) atTop (𝓝 u) := by
    have eq (a : ℕ) : ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z))
        (Y.slots (Fin.last Y.d)).value (coordinateLine (Fin.castAdd Y.k z) (x (v a)) 1 (h (v a))) /
          θ.value (v a) = u := by
      rw [physicalHit (v a), absWidth]
      have value : ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z))
          (Y.slots (Fin.last Y.d)).value (y (v a)) = w (v a) := by
        rw [read]
        simp only [derivativeValues, StageHistory.value, PacketFormula.value,
          PacketFormula.eval_iterate_deriv, PacketFormula.eval, y, Function.comp_apply]
      rw [value]
      exact sign a
    simpa only [eq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u))
  have centerBound : ∀ᶠ a in atTop, Y.history.value
      ((PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)) (x (v a)) ≤
      C * σ (cut a) ^ (2*l) := by
    filter_upwards [strictCut.tendsto_atTop.eventually center] with a ha
    change Y.history.value _ (Y.inputAt Z prior (Z.anchors.point (v a))) ≤ _
    rw [← centerRead (v a)]
    exact (le_abs_self _).trans ha
  obtain ⟨limit,_⟩ := Y.promoted_limit (Fin.last Y.d) z high multiple hl
    (x ∘ v) (h ∘ v) (σ ∘ cut) (θ.value ∘ v)
    (fun a q hq => (readWindow a q hq).1)
    (Eventually.of_forall fun a q hq => (readWindow a q hq).2)
    (fun a => gap (v a)) (small.comp hv.tendsto_atTop) input hg
    (top.comp hv.tendsto_atTop) hu (fun a => θ.positive (v a)) (fun a => nonneg (cut a))
    (ratio.comp strictCut.tendsto_atTop) hC centerBound
  refine ⟨cut,strictCut,nz,g * (g⁻¹ * u) ^ p / (p.factorial : ℝ),?_,?_⟩
  · exact div_ne_zero (mul_ne_zero hg (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hg) hu)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · refine limit.congr fun a => ?_
    dsimp only [Function.comp_apply]
    rw [physicalHit (v a)]
    exact congrArg (· / θ.value (v a) ^ p) (physical (v a))

theorem projected.transverse_physical_limit {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (projection : projected X i p Z j l s w) (high : 1 < p)
    (θ : NumericalWidth) (absWidth : ∀ a, θ.value a = |w a|)
    (t : ℕ → ℕ) (ht : StrictMono t) (σ : ℕ → ℝ) (nonneg : ∀ a, 0 ≤ σ a)
    (ratio : Tendsto (fun a => σ a / θ.value (t a)) atTop (𝓝 0))
    {C : ℝ} (hC : 1 ≤ C) (center : ∀ᶠ a in atTop, |Z.samples j (t a)| ≤ C * σ a ^ (2*l)) :
    ∃ (v : ℕ → ℕ), StrictMono v ∧
      ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero) (c : ℝ), c ≠ 0 ∧
        Tendsto (fun a => (X.samples i (s (v a)) / X.leadingSize i nz (s (v a))) /
          θ.value (v a) ^ p) atTop (𝓝 c) := by
  obtain ⟨v,hv,nz,c,hc,limit⟩ :=
    projection.transverse_physical_limit_along high θ absWidth t ht σ nonneg ratio hC center
  exact ⟨t ∘ v,ht.comp hv,nz,c,hc,limit⟩

/-- At the visible center with unbounded ratio, normalize the actual
physical samples using the transverse width and the old leading monomial. -/
theorem unbounded_physical_limit {i : Fin (X.d+1)} {p : ℕ} (high : 1 < p)
    {mode : Mode} {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ}
    {w : ℕ → ℝ} {θ : NumericalWidth} (call : centerCall X i p mode Z j l s w θ)
    (seen : Visible θ (Z.samples j)) (output : VisibleOutput Z j)
    (unbounded : ¬ boundedRatio Z j l w) :
    transverse mode s w θ ∧ ∃ (v : ℕ → ℕ), StrictMono v ∧
      ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero) (c : ℝ), c ≠ 0 ∧
        Tendsto (fun a => (X.samples i (s (v a)) / X.leadingSize i nz (s (v a))) /
          θ.value (v a) ^ p) atTop (𝓝 c) := by
  obtain ⟨projection,floor,_⟩ := call
  have hl := projection.2.2.2.1
  have width := transverse_of_unbounded j l hl mode s w θ floor seen output unbounded
  obtain ⟨TagI,mI,kI,nI,dI,FI,bI,YI,BI,HI,
    TagE,mE,kE,nE,dE,FE,bE,YE,BE,HE,C,r,L,ok,unit,control⟩ := output
  let E := HE.endpoint
  let slot := C.outputSlot j ok.1.slots
  let nz := unit.choose
  let σ := centerScale E slot nz l
  have align (a : ℕ) : E.samples slot a = Z.samples j (C.index a) := by
    change (E.slots slot).value (E.anchors.point a) = _
    rw [ok.1.values j _ (E.anchors.admissible a), ok.1.exact_hit]
    rfl
  obtain ⟨C₀,hC,bound⟩ := unit_center_bound E slot l hl unit nz
  have cent : ∀ᶠ a in atTop, |Z.samples j (C.index a)| ≤ C₀ * σ a ^ (2*l) := by
    filter_upwards [bound] with a ha
    rw [← align]
    exact ha
  have ratio := (unbounded_ratio j l w C r L ok unit control unbounded nz).2
  exact ⟨width, projection.transverse_physical_limit high θ width.1
    C.index ok.1.strict σ (fun a => (centerScale_pos E slot nz l a).le)
    (by simpa only [width.1] using ratio) hC cent⟩

/-- The nonzero Taylor limit excludes a sequence of exact zeros. -/
theorem unbounded_exact_of_physical {i : Fin (X.d+1)} {p : ℕ} (high : 1 < p)
    (zeros : asks X i .zeros) {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ}
    {w : ℕ → ℝ} {θ : NumericalWidth} (call : centerCall X i p .zeros Z j l s w θ)
    (seen : Visible θ (Z.samples j)) (output : VisibleOutput Z j)
    (unbounded : ¬ boundedRatio Z j l w) : ExactOutput X i := by
  exfalso
  obtain ⟨_,v,_,xNZ,c,hc,limit⟩ := unbounded_physical_limit high call seen output unbounded
  obtain ⟨a,hn⟩ := (limit.eventually_ne hc).exists
  apply hn
  simp [show X.samples i (s (v a)) = 0 from zeros _]

/-- The nonzero Taylor limit on a visible width makes the leading
monomial negligible on the selected physical hits in coarse mode. -/
theorem unbounded_coarse_of_physical (calculus : Packages.FormulaPacketClosure source)
    (retest : Retests source) (insert : InsertFloor source) (room : InitialRoom source)
    {i : Fin (X.d+1)} {p : ℕ} (high : 1 < p) (δ : NumericalWidth)
    (tiny : asks X i (.coarse δ)) {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ}
    {w : ℕ → ℝ} {θ : NumericalWidth} (call : centerCall X i p (.coarse δ) Z j l s w θ)
    (seen : Visible θ (Z.samples j)) (output : VisibleOutput Z j)
    (unbounded : ¬ boundedRatio Z j l w) : CoarseOutput X i δ := by
  obtain ⟨width,v,hv,nz,c,hc,limit⟩ := unbounded_physical_limit high call seen output unbounded
  have strict := call.1.2.1.comp hv
  have visible : Visible (alongFloor δ (s ∘ v) strict) (θ.value ∘ v) := by
    obtain ⟨equal,zero | ⟨δ',hs,kind,old⟩⟩ := width
    · cases zero
    · rcases kind with bad | same
      · cases bad
      · cases Mode.coarse.inj same
        obtain ⟨N,hN,bound⟩ := old
        refine ⟨N,hN,?_⟩
        filter_upwards [hv.tendsto_atTop.eventually bound] with a ha
        change δ.value (s (v a)) ^ N ≤ |θ.value (v a)|
        rw [equal,abs_abs]
        exact ha
  let normalized (a : ℕ) := X.samples i (s (v a)) / X.leadingSize i nz (s (v a))
  have factor : ∀ᶠ a in atTop, X.samples i (s (v a)) =
      X.leadingSize i nz (s (v a)) * normalized a := by
    refine Eventually.of_forall fun a => ?_
    have hn : X.leadingSize i nz (s (v a)) ≠ 0 := Real.exp_ne_zero _
    dsimp only [normalized]
    field_simp [hn]
  have negligible := VisibleCenter.leading_negligible_of_promoted_limit
    (fun a => θ.positive (v a)) visible hc limit factor
      (negligible_reindex (show FloorNegligible δ (X.samples i) from tiny) (s ∘ v) strict)
  let t := (s ∘ v) ∘ Nat.succ
  have hs : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h
  have ht := strict.comp hs
  have positive : 0 < t 0 := (Nat.zero_le ((s ∘ v) 0)).trans_lt (strict Nat.zero_lt_one)
  apply coarse_of_selected_leading calculus retest insert room X i δ t ht positive
  intro newNZ
  exact negligible_reindex negligible Nat.succ hs

#print axioms projected.transverse_physical_limit
#print axioms unbounded_physical_limit
#print axioms unbounded_exact_of_physical
#print axioms unbounded_coarse_of_physical

end Hilbert16.CleanRoom.InductionCases
