import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMoveProducts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAffine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPassive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.RetestAffineChoice
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Core
/-! # Retesting ordinary substitutions on scheduled products -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryPacketPackages Hilbert16.OrdinaryProducers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

/-- The list records of the three ordinary substitutions on the
actual reached products. These concern the transformed fields before
selection of their new reference sequences.
Source: `04-calculus.tex:95–127,223–241,1089–1137`. -/
structure ScheduledMoveRecords (source : RootCertificate P B) : Prop where
  affine : ∀ (D : ScheduledPreparedEndpoint source) (c : Space D.n) (L : Space D.n ≃L[ℝ] Space D.n),
    ScheduledPreparedRecorded (affineCore D.b c L (D.slots 0).core)
      (fun i => affineCore D.b c L (D.slots i).core)
  passive : ∀ (D : ScheduledPreparedEndpoint source) {q : ℕ} (r : Space q),
    ScheduledPreparedRecorded (passiveCore (D.slots 0) q r) (fun i => passiveCore (D.slots i) q r)
  restrict : ∀ {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K}
    {Y : Fin (d+1) → RealPacketField Tag G (N+1) 0}
    {A : PacketRegimeWitness (Y 0).core} {free : Fin k ↪o Fin K},
    ScheduledPreparedChain source free Y A →
    ScheduledPreparedRecorded (sectionCore (Y 0).core) (fun i => sectionCore (Y i).core)

namespace ScheduledPreparedRetention

variable {E R S : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention R S)
  {u v : ℕ → ℕ} (records : ScheduledMoveRecords source)

/-- The affine lift fixes all inserted coordinates. Its inverse
carries the samples on the same incoming sequence.
Source: `04-calculus.tex:1121–1133`. -/
theorem replayAt_affine {c : Space E.n} {L : Space E.n ≃L[ℝ] Space E.n}
    (old : Move.ScheduledPreparedMove (.affine E.b c L) E.slots E.anchors)
    (hv : StrictMono v) (prior : g.ReplayAt E u (old.clock ∘ v)) :
    g.ReplayAt (E.chain.move (.affine E.b c L) old).endpoint u v := by
  obtain ⟨D, p, w, hw, ins, paired, hit, keep⟩ := prior
  obtain ⟨c', L', lift⟩ := RetainedAffine.exists_extension p.ordinary E.b c L D.b p.base
  let new : Move.ScheduledPreparedMove (.affine D.b c' L') D.slots D.anchors :=
    Move.ScheduledPreparedMove.affine_of_record L' D.chain.rawReady.2.2.1
      D.chain.rawReady.2.2.2 (D.chain.recorded.affine L')
  exact p.replayAt_affine_pair lift old g hv hw ins paired hit keep new

include records

/-- The extra passive samples follow the selected output sequence
exactly. Their convergence follows by passing to that subsequence.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269`. -/
theorem replayAt_passive {q : ℕ} {r : Space q} {z : ℕ → Space q} {hz : Tendsto z atTop (𝓝 r)}
    (old : Move.ScheduledPreparedMove (.passive E.b r z hz) E.slots E.anchors)
    (hv : StrictMono v) (prior : g.ReplayAt E u (old.clock ∘ v)) :
    g.ReplayAt (E.chain.move (.passive E.b r z hz) old).endpoint u v := by
  obtain ⟨D, p, w, hw, ins, paired, hit, keep⟩ := prior
  have limit := hz.comp (hv.comp hw).tendsto_atTop
  let new : Move.ScheduledPreparedMove (.passive D.b r (z ∘ (v ∘ w)) limit) D.slots D.anchors :=
    Move.ScheduledPreparedMove.passive_of_record limit D.chain.rawReady (records.passive D r)
  exact p.replayAt_passive_pair g old new hv hw ins paired hit keep (fun _ => rfl)

variable {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}

/-- The refined base is zero in both the retained and inserted
coordinates. Its final input is the one deleted by the section.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:710–748`. -/
theorem replayAt_section {Y : Fin (d+1) → RealPacketField Tag G (N+1) 0}
    {A : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y A}
    (old : Move.ScheduledPreparedMove (.section N) Y A)
    (hv : StrictMono v) (prior : g.ReplayAt H.endpoint u (old.clock ∘ v)) :
    g.ReplayAt (H.move (.section N) old).endpoint u v := by
  obtain ⟨⟨Tw, Mw, Kw, L, dw, Gw, z, Yw, Bw, fw, W⟩, p, w, hw, ins, paired, hit, keep⟩ := prior
  have dimension : N + 1 ≤ L := by
    let embedding : Fin (N + 1) ↪ Fin L := p.ordinary
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding embedding
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, L = l + 1 := ⟨L - 1, by omega⟩
  have hz : z = 0 := by
    funext j
    by_cases kept : j ∈ range p.ordinary
    · obtain ⟨i, rfl⟩ := kept
      exact p.base i
    · exact paired.2.1.2 j kept
  subst z
  obtain ⟨new⟩ := Move.ScheduledPreparedMove.section_of_record (B := Bw) W.rawReady (records.restrict W)
  exact replayAt_section_pair g (HU := H) (HW := W) p old new hv hw ins paired hit keep

/-- All three kinds of moves use the old operation's incoming
indices in the preceding comparison.
Source: `04-calculus.tex:95–127,1121–1135`. -/
theorem replayAt_ordinaryMove {b' : Space N} {Y : Fin (d+1) → RealPacketField Tag G N b'}
    {A : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y A}
    {l : ℕ} {c : Space l} (change : Move b' c) (old : Move.ScheduledPreparedMove change Y A)
    (hv : StrictMono v) (prior : g.ReplayAt H.endpoint u (old.clock ∘ v)) :
    g.ReplayAt (H.move change old).endpoint u v := by
  cases change with
  | affine => exact g.replayAt_affine (E := H.endpoint) old hv prior
  | passive => exact g.replayAt_passive records (E := H.endpoint) old hv prior
  | «section» => exact g.replayAt_section records (H := H) old hv prior

#print axioms replayAt_affine
#print axioms replayAt_passive
#print axioms replayAt_section
#print axioms replayAt_ordinaryMove

end ScheduledPreparedRetention
end Hilbert16.CleanRoom
