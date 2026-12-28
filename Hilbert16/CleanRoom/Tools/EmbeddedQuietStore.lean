import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
/-! # A named width in the retained history

Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The extra scalar is outside the retained names. Each earlier map
keeps its identity on every admitted regime of the post-store room. -/
theorem EmbeddedFreeSteps.storeRight (steps : p.EmbeddedFreeSteps sub)
    (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
    (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
    (can : Stage.canStore D.slots D.anchors f ok) :
    (p.storeRight f adm ok pos can).EmbeddedFreeSteps (sub ∘ storeClock f ok can) := by
  let Y := rightStored f adm ok pos can
  let out := p.storeRight f adm ok pos can
  let s := storeClock f ok can
  have strict : StrictMono s := storeClock_strict f ok can
  let q' (q : Position source (D.n+D.k)) : Position source (Y.n+Y.k) :=
    ⟨q.before,q.instruction,q.input ∘ id,q.index ∘ s⟩
  have path : Y.path = Position.append D D.path (.absorb f) id s := by cases D; rfl
  obtain ⟨tail,input,_⟩ := Endpoint.at_last_step path
  have pre : PairedPaths (out.EmbeddedFreeStep (sub ∘ s)) (fun q => out.quietWithNames q.instruction)
      E.path (D.path.map q') := by
    rw [← List.map_id E.path]
    apply PairedPaths.map steps id q'
    · intro old new h
      obtain ⟨g,t,same,keep,step,slots,store,clock,maps⟩ := h
      refine ⟨g,t,same,keep,step,slots,?_,strict.tendsto_atTop.eventually clock,?_⟩
      · cases old.instruction <;> exact store
      · intro B
        have pull := maps.on_earlier tail B
        rwa [input] at pull
    · intro _ h
      exact h
  unfold EmbeddedFreeSteps
  rw [path,← List.append_nil E.path]
  apply pre.append
  refine .quiet ⟨trivial,?_⟩ .nil
  rintro ⟨i,eq⟩
  change (p.slot i).val = D.d+1 at eq
  have := (p.slot i).isLt
  omega

#print axioms EmbeddedFreeSteps.storeRight

end Hilbert16.CleanRoom.Retention
