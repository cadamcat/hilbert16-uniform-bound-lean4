import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
/-! # Selecting the right chart of an ordered retest

An additional selection of the refined chart keeps every old
slot and reindexes the actual comparison clock.
Source: `05-elimination.tex:35–48,256–262,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D) {sub t : ℕ → ℕ} (ht : StrictMono t)

/-- The retained names and inputs are unchanged by selecting anchors
on the target chart. -/
def selectRight : Retention E (D.selectAnchors t ht) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := p.base
  original := p.original
  oldFree := p.oldFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

set_option backward.isDefEq.respectTransparency false in
/-- A target selection leaves the source history fixed and appends
one quiet position beyond the entire retained comparison. -/
theorem selectRight_chronological (before : p.Chronological sub) :
    (p.selectRight ht).Chronological (sub ∘ t) := by
  let q := p.selectRight ht
  have room : q.SameStage (sub ∘ t) := by
    obtain ⟨mono,hits,time,⟨r,hr,room⟩,arrays⟩ := before.1
    exact ⟨mono.comp ht,ht.tendsto_atTop.eventually hits,ht.tendsto_atTop.eventually time,
      ⟨r,hr,ht.tendsto_atTop.eventually room⟩,arrays⟩
  have embedded : p.EmbeddedSteps sub := by
    rcases before.2.2 with plain | extended
    · exact (show p.chronological sub from ⟨before.1,before.2.1,plain⟩).embedded
    · exact extended
  refine ⟨room,before.2.1,Or.inr ?_⟩
  let newStep := fun x : Position source (D.n+D.k) =>
    (⟨x.before,x.instruction,x.input ∘ id,x.index ∘ t⟩ : Position source (D.n+D.k))
  unfold EmbeddedSteps
  change PairedPaths _ _ E.path (D.path.map newStep ++ [⟨D,.select,id,t⟩])
  rw [← List.append_nil E.path]
  apply PairedPaths.append
  · rw [← List.map_id E.path]
    refine embedded.map id newStep ?_ ?_
    · intro old new receipt
      obtain ⟨g,s,stage,ins,step,names,last,clock,maps⟩ := receipt
      exact ⟨g,s,stage,ins,step,names,last,ht.tendsto_atTop.eventually clock,
        ht.tendsto_atTop.eventually maps⟩
    · intro new quiet
      exact quiet
  · exact .quiet (.inl ⟨trivial,trivial⟩) .nil

#print axioms selectRight_chronological

end Hilbert16.CleanRoom.Retention
