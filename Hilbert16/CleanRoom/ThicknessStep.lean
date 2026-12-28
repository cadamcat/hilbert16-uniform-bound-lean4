import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.NormalizationStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The thickness change performed on a chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem Segment.stage_zero_ThicknessStep {X I E : Endpoint source} (C : Segment X I E) : C.stage 0 = I := by
  unfold Segment.stage Segment.boundary
  simp only [List.take_zero, List.flatMap_nil, List.length_nil, add_zero, Endpoint.instructions,
    List.length_map]
  exact C.earlier.atStep_length

namespace StageHistory

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- On a chart whose last ordinary coordinate is the physical width at
base zero, a regular width `v` and the passive values `ratio` of the new
variable give the thickness change as one history segment: store `v`,
insert the new variable, swap it before the width, store the width
equation `w - v^power u`, and solve it for `w`. The change is valid.
Source: `05-elimination.tex:51–66,233–262,345–352,917–926`. -/
theorem thickness_step (calculus : Packages.FormulaPacketClosure source)
    (v : StageWidth H.endpoint) (hv : v.Regular H.endpoint) (power : ℕ) (hp : 0 < power)
    (u : Space 1) (ratio : ℕ → Space 1) (hu : Tendsto ratio atTop (𝓝 u)) :
    ∃ (Tag' : Type) (D' : ℕ) (Y' : Fin (D' + 1) → RealPacketField Tag' G (n + 1) (Fin.append b u))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (S : Segment H.endpoint H.endpoint H'.endpoint),
      S.retention = Retention.identity H.endpoint ∧ S.Plain ∧
      S.changes = [.thickness b u ⟨v, power, hp⟩] ∧
      ∀ (j : ℕ) (c : Change M K), S.changes[j]? = some c → S.validChange j c := by
  -- store the width
  obtain ⟨ok₁, pos₁, stored₁, -, -, coeff₁, -⟩ := hv.store calculus
  let H₁ := H.absorb v.formula hv.admissible ok₁ pos₁ stored₁
  -- insert the new variable
  obtain ⟨ok₂, points₂⟩ := H₁.passive_step (calculus.1 H₁.endpoint).2.1 u ratio hu
  let M₁ := Move.passive (Fin.append b (0 : Space 1)) u ratio hu
  let H₂ := H₁.move M₁ ok₂ points₂
  -- move it before the width
  obtain ⟨ok₃, points₃⟩ := H₂.affine_step (calculus.1 H₂.endpoint).2.1
    (Fin.append (Fin.append b u) (0 : Space 1)) (Replacement.swap n)
  let M₂ := Move.affine (Fin.append (Fin.append b (0 : Space 1)) u)
    (Fin.append (Fin.append b u) (0 : Space 1)) (Replacement.swap n)
  let H₃ := H₂.move M₂ ok₃ points₃
  -- the stored width stays strict
  have strict₁ : PacketFormula.StrictArray (H₁.endpoint.slots (Fin.last (D + 1))) := by
    intro sign μ le
    rcases le.eq_or_lt with rfl | lt
    · exact coeff₁ sign
    · exact H₁.positive _ sign μ lt
  have strict₃ : PacketFormula.StrictArray (H₃.endpoint.slots (Fin.last (D + 1))) :=
    Move.slots_strict M₂ _ ok₃ _ (Move.slots_strict M₁ _ ok₂ _ strict₁)
  -- store the width equation
  let g := Replacement.widthEquation (D + 1) n M K power
  have adm : Stage.wellFormed H₃.endpoint.slots H₃.endpoint.anchors g :=
    Replacement.widthEquation_admissible power
  obtain ⟨ok₄, -, storable₄⟩ := (calculus.1 H₃.endpoint).1 g adm
  have pos₄ : ((H₃.packet g).get ok₄).Positive :=
    Replacement.widthEquation_positive H₃.endpoint.slots H₃.endpoint.anchors power
      strict₃.positive (Option.some_get ok₄).symm
  have stored₄ := (storable₄ pos₄).1
  let H₄ := H₃.absorb g adm ok₄ pos₄ stored₄
  -- solve it for the width
  have coeff₄ := Replacement.widthEquation_coefficient H₃.endpoint.slots H₃.endpoint.anchors
    power hp strict₃ (Option.some_get ok₄).symm
  have reg : Stage.Regular H₄.endpoint.slots (fun _ : Fin 1 => Fin.last (D + 1 + 1)) :=
    Stage.regular_of_last H₄.endpoint.slots (Fin.last (D + 1 + 1)) fun sign =>
      (congrArg (fun a => (a sign).coeff 0) (H₃.appended_array g adm ok₄ pos₄ stored₄)).trans
        (coeff₄ sign)
  obtain ⟨-, ok₅, s, strict, along⟩ := calculus.2.1 (l := n + 1) (q := 1) H₄ _ reg
  let H₅ := H₄.implicit _ reg ok₅ s strict along
  -- the segment
  have earlier : H.endpoint.Earlier H₅.endpoint :=
    ((((H.storeSegment v.formula hv.admissible ok₁ pos₁ stored₁).earlier.trans
      (H₁.move_earlier M₁ ok₂ points₂)).trans (H₂.move_earlier M₂ ok₃ points₃)).trans
      (H₃.storeSegment g adm ok₄ pos₄ stored₄).earlier).trans
      (H₄.implicit_earlier _ reg ok₅ s strict along)
  have expands : H.endpoint.instructions ++
      (Change.thickness b u ⟨v, power, hp⟩ : Change M K).instructions = H₅.endpoint.instructions := by
    rw [H₄.implicit_instructions _ reg ok₅ s strict along, H₃.absorb_instructions g adm ok₄ pos₄ stored₄,
      H₂.move_instructions M₂ ok₃ points₃, H₁.move_instructions M₁ ok₂ points₂,
      H.absorb_instructions v.formula hv.admissible ok₁ pos₁ stored₁]
    simp only [List.append_assoc, List.singleton_append]
    rfl
  let S := Segment.single earlier rfl rfl (Change.thickness b u ⟨v, power, hp⟩) expands
  have plain : S.Plain := Segment.single_plain _ _ _ _ _
  have changes : S.changes = [Change.thickness b u ⟨v, power, hp⟩] :=
    Segment.single_changes _ _ _ _ _
  have valid : ∀ (j : ℕ) (c : Change M K), S.changes[j]? = some c → S.validChange j c := by
    intro j c hc
    change ([Change.thickness b u ⟨v, power, hp⟩] : List (Change M K))[j]? = some c at hc
    rcases j with _ | j
    · have hc' : Change.thickness b u ⟨v, power, hp⟩ = c := Option.some.inj hc
      subst hc'
      simp only [Segment.validChange]
      rw [Segment.stage_zero_ThicknessStep]
      exact ⟨v, HEq.rfl, hv⟩
    · simp at hc
  exact ⟨_, _, _, _, H₅, S, rfl, plain, changes, valid⟩

#print axioms Segment.stage_zero_ThicknessStep
#print axioms thickness_step

end StageHistory

end Hilbert16.CleanRoom
