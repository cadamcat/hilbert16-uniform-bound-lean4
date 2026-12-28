import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreTransport
/-! # Bounded outputs after a selected product cut of the final chart

A selected product cut keeps the slot values and the logarithms of the final
chart and only shrinks its room to an open product about the base. On that
product the scales are unchanged, so every formula of the old slots has the same
values there, is admissible along the selected anchors, and stays bounded near
the base. With the formula closure its packet on the cut chart is formed and
positive. So every bounded output of a calculation is a bounded output of the
calculation followed by the cut. Source: `04-calculus.tex:223–241,561–615`,
`05-elimination.tex:84–98,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A bounded output of a calculation is a bounded output of the calculation
followed by a selected product cut of its final chart. -/
theorem Segment.boundedOutput_readingCut (calculus : Packages.FormulaPacketClosure source)
    {X I E : Endpoint source} (C : Segment X I E) {t : ℕ → ℕ} (ht : StrictMono t)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) {i : Fin (I.n + I.k)}
    (h : C.boundedOutput i) : (C.extend (E.readingSegment ht cut points)).boundedOutput i := by
  obtain ⟨f, adm, kind, read⟩ := h
  let Z := (E.selectedCut ht cut points).endpoint
  have inside : Inside (E.slots 0).core U W := cut.choose 0
  let S : Set (Space (E.n + E.k)) := productSet U W
  have hS : IsOpen S := productSet_open U W inside.1 inside.2.2.1
  have sub : S ⊆ (E.slots 0).core.realDomain := inside.2.2.2
  let τ : Fin (E.d+1) → Fin (E.d+1) := id
  let base' : Fin (E.d+1) → Space (E.n+E.k) → ℝ := fun j => (Z.slots j).value
  let base : Fin (E.d+1) → Space (E.n+E.k) → ℝ := fun j => (E.slots j).value
  have hbase : ∀ j, base' (τ j) = base j := fun _ => rfl
  have hscale : EqOn (Z.slots 0).scale (E.slots 0).scale S := by
    intro x hx
    funext l
    unfold RealPacketField.scale
    rw [dif_pos (show x ∈ (Z.slots 0).core.realDomain from hx), dif_pos (sub hx)]
    rfl
  obtain ⟨r₀, hr₀, ball_sub⟩ := Metric.isOpen_iff.mp inside.1 _ inside.2.1
  have room : ∀ q, ∀ s ∈ ball E.b r₀,
      Fin.append s (fun j => Z.anchors.point q (Fin.natAdd E.n j)) ∈ S := by
    intro q s hs
    have pt : Z.anchors.point q ∈ productSet U W := points q
    have e₁ : (fun j => Fin.append s (fun j => Z.anchors.point q (Fin.natAdd E.n j)) (Fin.castAdd E.k j)) = s :=
      funext fun j => Fin.append_left _ _ j
    show _ ∈ U ∧ _ ∈ W
    rw [e₁]
    refine ⟨ball_sub hs, ?_⟩
    convert pt.2 using 1
    funext j
    exact Fin.append_right _ _ j
  have same := PacketFormula.eval_map_eqOn τ hS hbase hscale f
  have adm' : Stage.wellFormed Z.slots Z.anchors (f.map id id id id) :=
    PacketFormula.Admissible.transfer τ hS hbase hscale t ht.tendsto_atTop (fun _ => rfl)
      (fun q => Z.anchors.admissible q) hr₀ room f adm
  refine ⟨f.map id id id id, adm', ?_, ?_⟩
  · rcases kind with ⟨j, rfl⟩ | ⟨ok, pos⟩
    · exact Or.inl ⟨j, rfl⟩
    · obtain ⟨ok₀, result₀, _⟩ := (calculus.1 E).1 f adm
      have bounded := Result.boundedNear_of_positive result₀ pos
      have bounded' : PacketFormula.BoundedNear Z.anchors.point Z.b (Z.history.value (f.map id id id id)) :=
        PacketFormula.BoundedNear.transfer t ht.tendsto_atTop (fun _ => rfl) hr₀
          (fun q s hs => same (room q s hs)) bounded
      obtain ⟨ok', result', _⟩ := (calculus.1 Z).1 (f.map id id id id) adm'
      exact Or.inr ⟨ok', result'.2.2.2 bounded'⟩
  · intro x hx
    rw [Segment.extend_atStart, Function.comp_apply,
      show (E.readingSegment ht cut points).atStart = id from (E.readingSegment_maps ht cut points).1]
    change C.atStart x i = _
    rw [read x (sub hx)]
    exact (same hx).symm

#print axioms Segment.boundedOutput_readingCut

end Hilbert16.CleanRoom
