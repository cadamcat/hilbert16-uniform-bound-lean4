import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RetestRightSelection
/-! # A selected target in the retained history

Source: `05-elimination.tex:43–48,256–262,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Selecting target anchors leaves each earlier map valid on every
admitted free regime of the selected target. -/
theorem EmbeddedFreeSteps.selectRight (steps : p.EmbeddedFreeSteps sub)
    {t : ℕ → ℕ} (ht : StrictMono t) : (p.selectRight ht).EmbeddedFreeSteps (sub ∘ t) := by
  let D' := D.selectAnchors t ht
  let out := p.selectRight ht
  let copy (q : Position source (D.n+D.k)) : Position source (D'.n+D'.k) :=
    ⟨q.before,q.instruction,q.input ∘ id,q.index ∘ t⟩
  have path : D'.path = Position.append D D.path .select id t := D.selectAnchors_path t ht
  obtain ⟨later,input,_⟩ := Endpoint.at_last_step path
  have pre : PairedPaths (out.EmbeddedFreeStep (sub ∘ t)) (fun q => out.quietWithNames q.instruction)
      E.path (D.path.map copy) := by
    rw [← List.map_id E.path]
    apply PairedPaths.map steps id copy
    · intro old new h
      obtain ⟨g,s,stage,keep,step,slots,store,clock,maps⟩ := h
      refine ⟨g,s,stage,keep,step,slots,store,ht.tendsto_atTop.eventually clock,?_⟩
      intro B
      have pull := maps.on_earlier later B
      rwa [input] at pull
    · intro _ h
      exact h
  unfold EmbeddedFreeSteps
  rw [path,← List.append_nil E.path]
  exact pre.append (.quiet ⟨trivial,trivial⟩ .nil)

/-- The measured continuation uses the embedded comparison together
with the actual primitive chart, including its initial reference clock. -/
theorem EmbeddedFreeSteps.starts (steps : p.EmbeddedFreeSteps sub) (stage : p.SameStage sub)
    (passive : p.Passive)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    p.Starts sub :=
  Or.inr ⟨⟨stage,passive,Or.inr (steps.at_anchors stage)⟩,stage.formulas,stage.leading,
    Retention.firstCompared_of_primitive primitive⟩

#print axioms EmbeddedFreeSteps.selectRight
#print axioms EmbeddedFreeSteps.starts

end Hilbert16.CleanRoom.Retention
