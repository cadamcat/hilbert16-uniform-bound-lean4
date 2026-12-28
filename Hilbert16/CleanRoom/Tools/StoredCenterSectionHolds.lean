import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.ProjectedSelected
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StoredCenterSection
import Hilbert16.CleanRoom.Tools.StoredChart
import Hilbert16.CleanRoom.Tools.StoredProjectedReplay
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The projected center after the stores of the ordinary inputs

Every selected projected center is realized after the stores of the ordinary
inputs: the chart stores its ordinary inputs and selects its anchors at the
indices of the projected center, the projected center is replayed on the
stored chart, and the replayed center is realized as the zero section of a
regular chart re-anchored at the physical hits, far out on the clock of the
replay. The stores and the selection read nothing new: they keep every input
and add no literal factor, so the segment from the original chart keeps its
hits, its back reading and the literal factor of the division.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,254–269,710–748,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

private theorem shape_cast_length {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (cs : List (Change m k)) :
    ((cs.map (Change.cast hm hk)).filterMap Change.shape).length = (cs.filterMap Change.shape).length := by
  subst hm
  subst hk
  have same : Change.cast (rfl : m = m) (rfl : k = k) = id := funext fun _ => rfl
  rw [same, List.map_id]

private theorem literalExponents_recast {m m' : ℕ} (h : m = m') (i : Instruction) :
    Instruction.literalExponents m' i =
      (Instruction.literalExponents m i).map (fun γ => γ ∘ Fin.cast h.symm) := by
  subst h
  have same : (fun γ : Space m => γ ∘ Fin.cast (rfl : m = m).symm) = id := funext fun γ => rfl
  rw [same, List.map_id]

private theorem stores_literal {source : RootCertificate P A} (X : Endpoint source) (M : ℕ) :
    ∀ x ∈ X.ordinaryStores ++ [.select], Instruction.literalExponents M x = [] := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [Endpoint.ordinaryStores, List.mem_ofFn] at hx
    obtain ⟨c, rfl⟩ := hx
    simp [Instruction.literalExponents, PacketFormula.literalExponents]
  · rw [List.mem_singleton] at hx
    subst hx
    rfl

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every selected projected center is realized after the stores of the
ordinary inputs. -/
theorem storedCenterSection {source : RootCertificate P A} (calculus : Packages.FormulaPacketClosure source)
    (arrays : PureSelectedGraphArrays source) : StoredCenterSection source := by
  intro X i p Z j l s w h hp
  have past := h.earlier
  obtain ⟨X₂, hX₂, p₀, v, S₀, instr₂, hn, hm, _, _, hv, idx, data, S₀p, S₀h, S₀instr, S₀rep, pnode, _, _,
    pslot, e, S₀input⟩ := X.stored_selected calculus past
  apply Reached.elim (h.replay_on_stored calculus arrays past hX₂ p₀ hv idx data hn pslot)
  rintro Z₂ ⟨j₂, s₂, w₂, τ, M, hsel, hτ, sIdx, wEq, sampEq⟩
  apply Reached.elim (hsel.physical_selected_section_with_geometry hp M)
  intro U hU'
  apply Reached.elim hU'
  rintro K ⟨C₂, t, a, dim, sec, C₂p, C₂h, _, C₂rep, C₂shape, _, _, lits, ⟨back₂, backRead, B₂, hB₂, backBound⟩,
    ht, floor, C₂idx, fields, _, physical, Y, z, _, _, axisY, slotY, ⟨W, b', u', hYW, hWU, dimY, Winstr, Uinstr⟩, _⟩
  obtain ⟨B', H', rfl, _, pts, _⟩ := fields
  -- the segment from the original chart
  have Cplain : (S₀.extend C₂).Plain := S₀p
  have Chits : (S₀.extend C₂).Hits := S₀h.extend C₂h C₂p
  have Cchanges : (S₀.extend C₂).changes =
      S₀.changes ++ C₂.changes.map (Change.cast S₀.sameFlag.symm S₀.sameFree.symm) := rfl
  have Crep : ∀ c ∈ (S₀.extend C₂).changes, c.Replayable := by
    intro c hc
    rw [Cchanges] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact S₀rep c hc
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact Change.Replayable.cast _ _ (C₂rep c' hc')
  have Cshape : 0 < (S₀.extend C₂).shape.length := by
    change 0 < ((S₀.extend C₂).changes.filterMap Change.shape).length
    rw [Cchanges, List.filterMap_append, List.length_append, shape_cast_length]
    have : 0 < (C₂.changes.filterMap Change.shape).length := C₂shape
    omega
  have Cindex : (S₀.extend C₂).index = S₀.index ∘ C₂.index := by
    rw [Segment.extend_index, ← C₂p.index]
  have S₀index : S₀.index = X.indexAt X₂ hX₂ := S₀p.index
  have Cinput (x : Space (U.n+U.k)) : (S₀.extend C₂).input x = S₀.input (C₂.input x) := by
    have e1 := congrFun (Segment.extend_input S₀ C₂) x
    rw [e1, C₂p.input]
    rfl
  -- the literal factor of the division
  have lits' : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      (S₀.extend C₂).literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)] := by
    intro nz
    obtain ⟨nz₂, first, _, _⟩ := data.stage.leading i nz
    have l₂ := lits nz₂
    unfold Segment.literalFactors at l₂ ⊢
    rw [Cchanges, List.flatMap_append, Change.flatMap_cast, S₀instr, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (stores_literal X X.m), List.nil_append]
    have recast : (C₂.changes.flatMap Change.instructions).flatMap (Instruction.literalExponents X.m) =
        ((C₂.changes.flatMap Change.instructions).flatMap (Instruction.literalExponents X₂.m)).map
          (fun γ => γ ∘ Fin.cast hm.symm) := by
      rw [List.map_flatMap]
      congr 1
      funext x
      exact literalExponents_recast hm x
    rw [recast, l₂, List.map_cons, List.map_nil, first]
    congr 1
    funext q
    have nodeEq : p₀.node q = Fin.cast hm.symm q := Fin.ext (pnode q)
    simp only [Function.comp_apply, Pi.neg_apply, raiseExponent, exponentCoordinates_ofCoordinates]
    rw [← nodeEq, extendScaleCoefficient_old]
  -- the back reading through the stores
  let ι : Space (X.n+X.k) →L[ℝ] Space (X₂.n+X₂.k) := coordinateSelector (Fin.cast e.symm)
  have ιS (x : Space (X₂.n+X₂.k)) : ι (S₀.input x) = x := by
    funext q
    simp only [ι, coordinateSelector_apply]
    rw [S₀input]
    simp
  have back' : ∃ back : Space (X.n+X.k) → Space U.n,
      (∀ x ∈ U.field.core.realDomain, back ((S₀.extend C₂).input x) = U.field.ordinaryInput x) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ q in atTop,
        DifferentiableAt ℝ back (X.anchors.point ((S₀.extend C₂).index q)) ∧
          ‖fderiv ℝ back (X.anchors.point ((S₀.extend C₂).index q))‖ ≤ B := by
    refine ⟨back₂ ∘ ι, ?_, B₂ * (‖ι‖ + 1), mul_pos hB₂ (by positivity), ?_⟩
    · intro x hx
      simp only [Function.comp_apply]
      rw [Cinput, ιS]
      exact backRead x hx
    · filter_upwards [backBound] with q hq
      obtain ⟨y, hy⟩ : ∃ y, y = X.anchors.point ((S₀.extend C₂).index q) := ⟨_, rfl⟩
      rw [← hy]
      have ιy : ι y = X₂.anchors.point (C₂.index q) := by
        rw [hy, congrFun Cindex q, Function.comp_apply, ← (S₀h.exact_hit (C₂.index q)), ιS]
      have diff : DifferentiableAt ℝ back₂ (ι y) := by
        rw [ιy]
        exact hq.1
      refine ⟨diff.comp y ι.differentiableAt, ?_⟩
      rw [fderiv_comp y diff ι.differentiableAt, ContinuousLinearMap.fderiv]
      have bound : ‖fderiv ℝ back₂ (ι y)‖ ≤ B₂ := by
        rw [ιy]
        exact hq.2
      calc ‖(fderiv ℝ back₂ (ι y)).comp ι‖ ≤ ‖fderiv ℝ back₂ (ι y)‖ * ‖ι‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B₂ * ‖ι‖ := mul_le_mul_of_nonneg_right bound (norm_nonneg _)
        _ ≤ B₂ * (‖ι‖ + 1) := by nlinarith [norm_nonneg ι]
  have Un : U.n = X.n := by
    have := axisY.2.1
    omega
  refine X₂.reached _ (Y.reached _ (W.reached _ (U.reached _ (H'.endpoint.reached _
    ⟨S₀.extend C₂, sec, τ ∘ t, a, z, p₀.slot i, b', u', hX₂, axisY.1, hYW, hWU, dim, Cplain, Chits, Crep, Un,
      Cshape, instr₂, pslot i, axisY, dimY, Winstr, Uinstr, lits', back', hτ.comp ht, ?_, ?_, ?_⟩))))
  · funext q
    rw [congrFun Cindex q, Function.comp_apply, S₀index, C₂idx]
    exact sIdx (t q)
  · refine ⟨j₂, slotY, fun q => ?_⟩
    change (Z₂.slots j₂).value (B'.point q) = Z.samples j (τ (t q))
    rw [pts]
    exact sampEq (t q) (floor q)
  · intro q
    exact (physical q).trans (wEq (t q) (floor q))

#print axioms storedCenterSection

end Hilbert16.CleanRoom.InductionCases
