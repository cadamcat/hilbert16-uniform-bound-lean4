import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.RestrictionPlain
import Hilbert16.CleanRoom.Tools.RestrictionSection
import Hilbert16.CleanRoom.Transport
/-! # Exact restriction after centering the ordinary base -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m n k M K l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {G : FlagSignature M K}
  {c : Space l}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + 1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core}

theorem exact_centered_section (H : StageHistory source Y B)
    (calculus : Packages.FormulaPacketClosure source)
    (zero : ∀ a, B.point a (Fin.castAdd K (Fin.last l)) = 0) :
    ∃ (Z : Endpoint source) (C : Segment H.endpoint H.endpoint Z),
      C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧ Z.n = l ∧
      (H.endpoint.history.chain.cutsKeepSlices → Z.history.chain.cutsKeepSlices) := by
  let oldBase := Fin.append c (0 : Space 1)
  let L : Space (l + 1) ≃L[ℝ] Space (l + 1) := ContinuousLinearEquiv.refl ℝ _
  let move := Move.affine oldBase (0 : Space (l+1)) L
  obtain ⟨ok, points⟩ := H.affine_step (calculus.1 H.endpoint).2.1 0 L
  let H₁ := H.move move ok points
  let h := H.move_earlier move ok points
  have eq : H.endpoint.instructions ++ (Change.affine (m := M) (k := K)
      oldBase (0 : Space (l+1)) L).instructions = H₁.endpoint.instructions :=
    (H.move_instructions move ok points).symm
  let V := Segment.single h rfl rfl (.affine oldBase (0 : Space (l+1)) L) eq
  have vp : V.Plain := ⟨rfl,rfl⟩
  have vh : V.Hits := by
    apply vp.hits
    intro a
    rw [vp.input, vp.index]
    change H.endpoint.inputAt H₁.endpoint h (H₁.endpoint.anchors.point a) =
      B.point (H.endpoint.indexAt H₁.endpoint h a)
    rw [H.move_inputAt move ok points h, H.move_indexAt move ok points h, H.move_anchors move ok points]
    exact Move.input_sample_affine _ _ _ _ _
  have z₁ (a : ℕ) : H₁.endpoint.anchors.point a (Fin.castAdd K (Fin.last l)) = 0 := by
    rw [H.move_anchors move ok points]
    change affinePacketInput K 0 oldBase L.symm (B.point a)
      (Fin.castAdd K (Fin.last l)) = 0
    rw [affinePacketInput_ordinary, affineOrdinaryMap]
    change (0 : ℝ) - oldBase (Fin.last l) + B.point a (Fin.castAdd K (Fin.last l)) = 0
    rw [zero, show (Fin.last l : Fin (l+1)) = Fin.natAdd l (0 : Fin 1) from rfl]
    simp [oldBase]
  obtain ⟨Z,S,sp,sh,steps,dim⟩ := H₁.exact_section calculus z₁
  refine ⟨Z,V.extend S,vp,vh.extend sh sp,?_,dim,fun before => ?_⟩
  swap
  · have middle := h.cutsKeepSlices_uncut before (V.uncut_of_single rfl (by intro bad; cases bad))
    exact S.earlier.cutsKeepSlices_uncut middle (S.uncut_of_single steps (by intro bad; cases bad))
  intro v hv
  rcases List.mem_append.mp hv with prior | later
  · have eq : v = .affine oldBase (0 : Space (l+1)) L :=
      List.mem_singleton.mp prior
    rw [eq]
    trivial
  · obtain ⟨v',hv',rfl⟩ := List.mem_map.mp later
    rw [steps] at hv'
    obtain rfl := List.mem_singleton.mp hv'
    exact Change.Structural.cast _ _ trivial

#print axioms exact_centered_section

end Hilbert16.CleanRoom.StageHistory
