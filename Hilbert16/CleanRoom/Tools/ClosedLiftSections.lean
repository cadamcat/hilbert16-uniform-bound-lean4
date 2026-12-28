import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveTrackingRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ClosedLiftReferences
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.CompletedComparedSection
import Hilbert16.CleanRoom.Tools.ReplayNamedSection
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeMoves
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthSlots
/-! # The sections of a closed comparison

The direct zero sections of two charts compared by a closed comparison with
hits are compared by a closed comparison: the restriction is paired with
the restriction through the comparison of the parents.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T TU TW : Type} {m n k MU KU NU MW KW NW dU dW : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+1) 0}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+1) 0}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two zero sections of a closed comparison with hits.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,636–659`. -/
theorem Retention.closed_section_core (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (p : Retention HU.endpoint HW.endpoint)
    (old : ((Move.section NU).calculate YU).isSome)
    (points : RegimeAt ((Move.section NU).slots YU old 0).core ((Move.section NU).sample KU BU.point))
    (new : ((Move.section NW).calculate YW).isSome)
    (points' : RegimeAt ((Move.section NW).slots YW new 0).core ((Move.section NW).sample KW BW.point))
    {sub : ℕ → ℕ} (here : p.FrontStage sub) {l : Bool}
    (pairs : Retention.ClosedPairs p sub true l HU.endpoint.path HW.endpoint.path)
    (names : HU.endpoint.d = HW.endpoint.d)
    (hit : ∀ᶠ a in atTop, p.project (HW.endpoint.anchors.point a) = HU.endpoint.anchors.point (sub a)) :
    ∃ out : Retention (HU.move (Move.section NU) old points).endpoint
        (HW.move (Move.section NW) new points').endpoint,
      out.Closed sub ∧ p.sameInsertion out ∧
      (HU.move (Move.section NU) old points).endpoint.d = (HW.move (Move.section NW) new points').endpoint.d ∧
      ∀ᶠ a in atTop, out.project ((HW.move (Move.section NW) new points').endpoint.anchors.point a) =
        (HU.move (Move.section NU) old points).endpoint.anchors.point (sub a) := by
  let E' := (HU.move (Move.section NU) old points).endpoint
  let V := (HW.move (Move.section NW) new points').endpoint
  have emb : Fin (NU+1) ↪ Fin (NW+1) := p.ordinary
  have le : NU+1 ≤ NW+1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding emb
  have dim : NU ≤ NW := by omega
  have shift : ∀ i : Fin (NU+1), (p.ordinary i).val = (NW+1-(NU+1))+i.val := here.2.1.1
  let sigma : Fin NU ↪ Fin NW := ⟨fun i => ⟨(p.ordinary i.castSucc).val,by rw [shift]; simp only [Fin.val_castSucc]; omega⟩,
    fun i j eq => Fin.castSucc_injective _ (p.ordinary.injective (Fin.ext (congrArg (fun a : Fin NW => a.val) eq)))⟩
  have firstOrd : ∀ i, (sigma i).val = (NW-NU)+i.val := by
    intro i
    change (p.ordinary i.castSucc).val = _
    rw [shift]
    simp only [Fin.val_castSucc]
    omega
  have ord := passiveSigma_of_first sigma p.ordinary dim firstOrd shift
  have lastIndex : p.ordinary (Fin.last NU) = Fin.last NW := by
    rw [show Fin.last NU = Fin.natAdd NU (0 : Fin 1) from rfl,show p.ordinary (Fin.natAdd NU (0 : Fin 1)) = passiveSigma sigma 1 (Fin.natAdd NU (0 : Fin 1)) from congrFun ord _]
    rw [passiveSigma,Fin.addCases_right]
    rfl
  have castIndex (j : Fin NU) : p.ordinary j.castSucc = (sigma j).castSucc := by
    rw [show j.castSucc = Fin.castAdd 1 j from rfl,show p.ordinary (Fin.castAdd 1 j) = passiveSigma sigma 1 (Fin.castAdd 1 j) from congrFun ord _]
    rw [passiveSigma,Fin.addCases_left]
    rfl
  let out := p.moved (Move.section NU) (Move.section NW) old new points points' sigma (fun _ => rfl)
  have pass : out.Passive := ⟨firstOrd,fun _ _ => rfl⟩
  have insertion : p.sameInsertion out := ⟨HEq.rfl,HEq.rfl,pass,by change NW-NU=NW+1-(NU+1); omega⟩
  have action : p.step (.restrict NU) (.restrict NW) := by
    right; right; right; left
    refine ⟨NU,NW,rfl,rfl,rfl,rfl,?_⟩
    change (p.ordinary (Fin.last NU)).val = NW
    rw [lastIndex]
    rfl
  have map := p.moved_map (Move.section NU) (Move.section NW) old new points points' sigma (fun _ => rfl)
    here.2.1 pass action
  have ordMap : ∀ x : Space NW, coordinateSelector (𝕜 := ℝ) p.ordinary ((Move.section NW).ordinary x) =
      (Move.section NU).ordinary (coordinateSelector (𝕜 := ℝ) sigma x) := by
    intro x
    funext j
    induction j using Fin.lastCases with
    | last => simp only [Move.ordinary,coordinateSelector_apply,lastIndex,Fin.snoc_last]
    | cast j => simp only [Move.ordinary,coordinateSelector_apply,castIndex,Fin.snoc_castSucc]
  have continuous : Tendsto (Move.section NW).ordinary (𝓝 (0 : Space NW)) (𝓝 (0 : Space (NW+1))) :=
    (Move.section NW).ordinary_tendsto
  have hits : ∀ᶠ a in atTop, out.project (V.anchors.point a) = E'.anchors.point (sub a) := by
    filter_upwards [hit] with a read
    change out.project (points'.choose.point a) = points.choose.point (sub a)
    rw [points'.choose_spec,points.choose_spec]
    change out.project (Move.remove NW KW (BW.point a)) = Move.remove NU KU (BU.point (sub a))
    rw [out.project_select]
    change p.project (BW.point a) = BU.point (sub a) at read
    rw [p.project_select,ord] at read
    rw [← read]
    change select sigma p.free (eraseGraphState (q := 1) (BW.point a)) =
      eraseGraphState (q := 1) (select (passiveSigma sigma 1) p.free (BW.point a))
    exact select_eraseGraphState sigma p.free (BW.point a)
  have stage : out.SameStage sub := p.sameStage_moved here.1 hits continuous map ordMap
  have comparison := MatchesAlongFree.moved p (Move.section NU) (Move.section NW) old new points points'
    sigma (fun _ => rfl) here.2.2.1 map
  have pairsT : Retention.ClosedPairs p sub true true HU.endpoint.path HW.endpoint.path := by
    cases l with
    | false => exact pairs.allow_last
    | true => exact pairs
  have closed : p.Closed sub := .stage here pairsT
  have moved := Retention.ClosedPairs.moved (p := p) (M := Move.section NU) (N := Move.section NW) (old := old)
    (new := new) (oldSamples := points) (newSamples := points') (ordinary := sigma)
    (base := fun _ => rfl) pairs closed here.2.2.2.1 (fun _ => names) here.1 here.2.1 insertion action
    (fun _ => trivial)
  have front : out.FrontStage sub := here.advance (HU.move_earlier (Move.section NU) old points)
    (HW.move_earlier (Move.section NW) new points')
    ⟨HEq.rfl,HEq.rfl,here.2.1,insertion.2.2.2.symm⟩ stage pass comparison
    (Retention.FrontRoom.afterMove (E := HU.endpoint) (M := Move.section NU) (old := old)
      (oldSamples := points) out)
  exact ⟨out, .stage front moved.1.allow_last, insertion, moved.2 rfl, hits⟩

set_option backward.isDefEq.respectTransparency false in
/-- The direct zero sections of two charts compared by a closed comparison with
hits are compared by a closed comparison on the same clock.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,636–659`. -/
theorem Retention.closed_section_pair {W U J K : Endpoint source} (p : Retention W U) {sub : ℕ → ℕ}
    (here : p.FrontStage sub) {l : Bool} (pairs : Retention.ClosedPairs p sub true l W.path U.path)
    (names : W.d = U.d) (hit : ∀ᶠ a in atTop, p.project (U.anchors.point a) = W.anchors.point (sub a))
    (old : SectionOf W J) (new : SectionOf U K) :
    ∃ q : Retention J K, q.Closed sub ∧ p.sameInsertion q ∧ J.d = K.d ∧
      ∀ᶠ a in atTop, q.project (K.anchors.point a) = J.anchors.point (sub a) := by
  have left : ActualStep W J (.restrict J.n) := old.2.2.2.1.actual_single old.2.2.2.2
  have right : ActualStep U K (.restrict K.n) := new.2.2.2.1.actual_single new.2.2.2.2
  have aux {W U J K : Endpoint source} {i j : Instruction}
      (left : ActualStep W J i) (right : ActualStep U K j)
      (p : Retention W U) (here : p.FrontStage sub) (pairs : Retention.ClosedPairs p sub true l W.path U.path)
      (names : W.d = U.d) (hit : ∀ᶠ a in atTop, p.project (U.anchors.point a) = W.anchors.point (sub a))
      (oi : i = .restrict J.n) (nj : j = .restrict K.n) :
      ∃ q : Retention J K, q.Closed sub ∧ p.sameInsertion q ∧ J.d = K.d ∧
        ∀ᶠ a in atTop, q.project (K.anchors.point a) = J.anchors.point (sub a) := by
    cases left <;> cases right
    all_goals try (cases oi)
    all_goals try (cases nj)
    case move.move =>
      rename_i l₁ c M ok points l₂ c' N ok' points'
      rcases W with ⟨T₀,M₀,K₀,n₀,d₀,G₀,b₀,Y₀,B₀,H₀⟩
      rcases U with ⟨T₁,M₁,K₁,n₁,d₁,G₁,b₁,Y₁,B₁,H₁⟩
      cases M <;> cases N
      all_goals try (cases oi)
      all_goals try (cases nj)
      case section.section =>
        exact Retention.closed_section_core H₀ H₁ p ok points ok' points' here pairs names hit
  exact aux left right p here pairs names hit rfl rfl

#print axioms Retention.closed_section_core
#print axioms Retention.closed_section_pair

end Hilbert16.CleanRoom
