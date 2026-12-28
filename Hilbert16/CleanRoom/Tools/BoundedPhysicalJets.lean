import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedCoefficients
import Hilbert16.CleanRoom.Tools.BoundedJetLimits
import Hilbert16.CleanRoom.Tools.BoundedPhysicalLimit
import Hilbert16.CleanRoom.Tools.NormalizedTopJetComparison
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.UnboundedCenterLine
import Hilbert16.CleanRoom.Tools.UnboundedLineBounds
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The bounded transverse jet at actual original hits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y Y' Z I E : Endpoint source}

private theorem reached_exists {goal : Endpoint source → Prop} (h : Reached source goal) :
    ∃ U, goal U := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,data⟩ := h
  exact ⟨_,data⟩

private theorem axis.same_jet_history {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n} {z' : Fin Y'.n}
    (h : axis X i p Y z) (h' : axis X i p Y' z')
    (prior : Y.Earlier Z) (prior' : Y'.Earlier Z) : Y = Y' := by
  obtain ⟨_,_,_,_,nz,c,L,steps⟩ := h
  obtain ⟨_,_,_,_,nz',c',L',steps'⟩ := h'
  have len : Y.path.length = Y'.path.length := by
    have a := congrArg List.length steps
    have b := congrArg List.length steps'
    simp [Endpoint.instructions] at a b
    omega
  exact prior.atStep_length.symm.trans ((congrArg Z.atStep len).trans prior'.atStep_length)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- On one selected physical clock, the normalized directional derivatives read the differentiated
Taylor polynomial, on the same physical clock and original ordinary line. -/
theorem projected.bounded_physical_jets_with_top {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (high : 1 < p)
    (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular)
    (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero)
    (unit : E.UnitAt (C.outputSlot j ok.1.slots))
    (t : ℕ → ℕ) (ht : StrictMono t) (u : ℝ)
    (ratio : Tendsto (fun a =>
      w (C.index (t a)) / centerScale E (C.outputSlot j ok.1.slots) nz l (t a)) atTop (𝓝 u)) :
    Reached source fun Y => ∃ (z : Fin Y.n) (prior : Y.Earlier Z)
      (v : ℕ → ℕ) (g : ℝ) (γ : ℕ → ℝ),
      axis X i p Y z ∧ StrictMono v ∧ g ≠ 0 ∧ (∃ q < p-1, γ q ≠ 0) ∧
      Tendsto (fun a =>
        ambientJet (List.replicate p (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
          (Y.anchors.point (Y.indexAt Z prior (C.index (t (v a)))))) atTop (𝓝 g) ∧
      ∀ q < p, Tendsto (fun a => (g⁻¹)^q * ambientJet
        (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.anchors.point (Y.indexAt Z prior (C.index (t (v a))))) /
          centerScale E (C.outputSlot j ok.1.slots) nz l (t (v a)) ^ (p-q)) atTop
        (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p g g⁻¹ γ)).eval u)) := by
  obtain ⟨Y,z,prior,nzX,axisH,physical,readW,center,same,gap⟩ :=
    reached_exists h.center_line
  obtain ⟨Y',z',prior',v,γ,axisH',hv,survives,limits⟩ :=
    reached_exists (h.selected_coefficients C r L ok nz unit t ht)
  have eq := axisH.same_jet_history axisH' prior prior'
  subst Y'
  have sameZ : z' = z := Fin.ext (by
    have a := axisH.2.2.2.1
    have b := axisH'.2.2.2.1
    omega)
  subst z'
  let x := Y.inputAt Z prior ∘ Z.anchors.point
  let y := Y.anchors.point ∘ Y.indexAt Z prior
  let q := Fin.castAdd Y.k z
  let height (a : ℕ) := y a q - x a q
  let σ := centerScale E (C.outputSlot j ok.1.slots) nz l
  obtain ⟨endLine,small,K',bound⟩ := prior.physical_line_bounds z same p
  obtain ⟨g,hg,top⟩ := axisH.2.2.1.top_jet_tracking prior.tracks_anchors
    (Eventually.of_forall fun a => prior.inside _ (Z.anchors.admissible a))
  have readDerivative (a : ℕ) :
      ambientJet (List.replicate (p-1) q) (Y.slots (Fin.last Y.d)).value (y a) = w a := by
    rw [readW,derivativeValues]
    simp only [Function.comp_apply,StageHistory.value,PacketFormula.value,PacketFormula.eval_iterate_deriv,PacketFormula.eval,q,y]
  let cv := C.index ∘ t ∘ v
  have cvMono := ok.1.strict.comp (ht.comp hv)
  obtain ⟨N',roomTail⟩ := eventually_atTop.mp (cvMono.tendsto_atTop.eventually bound)
  let a' (a : ℕ) := a+N'
  have ha' : StrictMono a' := fun a b hab => Nat.add_lt_add_right hab _
  let v' := v ∘ a'
  let tv := t ∘ v'
  let ct := C.index ∘ tv
  have ht' := ht.comp (hv.comp ha')
  have ctMono := ok.1.strict.comp ht'
  let x' := x ∘ ct
  let h' := height ∘ ct
  let σ' := σ ∘ tv
  have room (a : ℕ) (b : ℝ) (hb : b ∈ uIcc (0 : ℝ) (h' a)) :
      coordinateLine q (x' a) 1 b ∈ (Y.slots (Fin.last Y.d)).core.realDomain :=
    (roomTail (a' a) (by dsimp [a']; omega) b hb).1
  have derivatives : ∀ᶠ a in atTop, ∀ b ∈ uIcc (0 : ℝ) (h' a),
      |ambientJet (List.replicate (p+1) q) (Y.slots (Fin.last Y.d)).value
        (coordinateLine q (x' a) 1 b)| ≤ K' :=
    Eventually.of_forall fun a b hb => (roomTail (a' a) (by dsimp [a']; omega) b hb).2
  have input : Tendsto (fun a => ambientJet (List.replicate (p-1) q)
      (Y.slots (Fin.last Y.d)).value (coordinateLine q (x' a) 1 (h' a)) / σ' a)
      atTop (𝓝 u) := by
    refine (ratio.comp (hv.comp ha').tendsto_atTop).congr fun a => ?_
    change w (ct a) / σ' a = ambientJet (List.replicate (p-1) q)
      (Y.slots (Fin.last Y.d)).value (coordinateLine q (x (ct a)) 1 (height (ct a))) / σ' a
    rw [endLine,readDerivative]
  have lower (i : ℕ) (hi : i < p-1) : Tendsto (fun a =>
      ambientJet (List.replicate i q) (Y.slots (Fin.last Y.d)).value (x' a) /
        σ' a ^ (p-i)) atTop (𝓝 (γ i)) := (limits i hi).comp ha'.tendsto_atTop
  apply Y.reached
  have yTrack : Tracks Y.anchors.point Y.b (Y.anchors.point ∘ Y.indexAt Z prior) (Y.indexAt Z prior) :=
    Tracks.self (Endpoint.indexAt_strictMono prior).tendsto_atTop Y.anchors.ordinary_converges
  have topY := axisH.2.2.1.top_jet_same_limit prior.tracks_anchors
    (Eventually.of_forall fun a => prior.inside _ (Z.anchors.admissible a)) yTrack
    (Eventually.of_forall fun a => Y.anchors.admissible _) top
  refine ⟨z,prior,v',g,γ,axisH,hv.comp ha',hg,survives,topY.comp ctMono.tendsto_atTop,?_⟩
  intro j hj
  have lim := VisibleCenter.line_jet_limit (Y.slots (Fin.last Y.d)).value q high hj x' h' σ'
    (Y.slots (Fin.last Y.d)).core.realDomain (Y.slots (Fin.last Y.d)).core.realDomain_open
    (Y.slots (Fin.last Y.d)).analytic room derivatives (fun a => gap (ct a))
    (small.comp ctMono.tendsto_atTop) input hg (top.comp ctMono.tendsto_atTop) lower
  refine lim.congr fun a => ?_
  change (g⁻¹)^j * ambientJet (List.replicate j q) (Y.slots (Fin.last Y.d)).value
      (coordinateLine q (x (ct a)) 1 (height (ct a))) / σ' a ^ (p-j) = _
  rw [endLine]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- On one selected physical clock, the normalized directional derivatives read the differentiated
Taylor polynomial, on the same physical clock and original ordinary line. -/
theorem projected.bounded_physical_jets {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (high : 1 < p)
    (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular)
    (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero)
    (unit : E.UnitAt (C.outputSlot j ok.1.slots))
    (t : ℕ → ℕ) (ht : StrictMono t) (u : ℝ)
    (ratio : Tendsto (fun a =>
      w (C.index (t a)) / centerScale E (C.outputSlot j ok.1.slots) nz l (t a)) atTop (𝓝 u)) :
    Reached source fun Y => ∃ (z : Fin Y.n) (prior : Y.Earlier Z)
      (v : ℕ → ℕ) (g : ℝ) (γ : ℕ → ℝ),
      axis X i p Y z ∧ StrictMono v ∧ g ≠ 0 ∧ (∃ q < p-1, γ q ≠ 0) ∧
      ∀ q < p, Tendsto (fun a => (g⁻¹)^q * ambientJet
        (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.anchors.point (Y.indexAt Z prior (C.index (t (v a))))) /
          centerScale E (C.outputSlot j ok.1.slots) nz l (t (v a)) ^ (p-q)) atTop
        (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p g g⁻¹ γ)).eval u)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,H,z,prior,v,g,γ,axisH,hv,hg,survives,_,lim⟩ :=
    h.bounded_physical_jets_with_top high C r L ok nz unit t ht u ratio
  exact H.endpoint.reached _ ⟨z,prior,v,g,γ,axisH,hv,hg,survives,lim⟩

#print axioms projected.bounded_physical_jets_with_top
#print axioms projected.bounded_physical_jets

end Hilbert16.CleanRoom.InductionCases
