import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AdjustedRetest
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Placement at the primitive chart of a floor

The added ordinary variables precede the old variables, and
the increasing sample map is recovered from the original indices.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:43–48,593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I J : Endpoint source}
  {g : Retention I J} {s t : ℕ → ℕ}

theorem Retention.Primitive.select_literalStart (prim : g.Primitive s)
    (ht : StrictMono t) : (g.selectRefined ht).LiteralStart (s ∘ t) := by
  have chron := g.chronological_initialSelect ht prim
  refine Or.inr ⟨chron,chron.1.formulas,chron.1.leading,?_⟩
  have ei : I.first = I := by rw [Endpoint.first,prim.1]
  have ej : (J.selectAnchors t ht).first = J := by
    rw [Endpoint.first_selectAnchors,Endpoint.first,prim.2.1]
  rw [ei,ej]
  exact ⟨g,s,prim,HEq.rfl,HEq.rfl,prim.2.2.1,rfl⟩

theorem Retention.Primitive.select_starts (prim : g.Primitive s)
    (ht : StrictMono t) : (g.selectRefined ht).Starts (s ∘ t) :=
  (prim.select_literalStart ht).starts

namespace FloorPlan

variable (R : FloorPlan I)

theorem retained_limit (j : Fin I.n) :
    R.extension.flag.ordinaryLimit (R.extension.retainedOrdinary j) = I.b j := by
  have lim := tendsto_pi_nhds.mp R.extension.flag.ordinary_converges
    (R.extension.retainedOrdinary j)
  have old := tendsto_pi_nhds.mp
    (I.anchors.ordinary_converges.comp R.extension.strictMono.tendsto_atTop) j
  exact tendsto_nhds_unique lim (old.congr (fun a => (R.extension.retained_values a j).symm))

theorem passive_limit (p : Retention I J)
    (size : J.n - I.n = R.extension.ordinaryCount - I.n) :
    J.n = R.extension.ordinaryCount := by
  have a : I.n ≤ J.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have b : I.n ≤ R.extension.ordinaryCount :=
    by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding R.extension.retainedOrdinary
  omega

theorem same_ordinary {d : ℕ} {c : Space R.extension.ordinaryCount}
    {Z : Fin (d + 1) → RealPacketField U R.extension.signature R.extension.ordinaryCount c}
    {D : PacketRegimeWitness (Z 0).core} (H : StageHistory source Z D)
    (p : Retention I H.endpoint) (pass : p.Passive) :
    p.ordinary = R.extension.retainedOrdinary ∧ c = R.extension.flag.ordinaryLimit := by
  have eq : p.ordinary = R.extension.retainedOrdinary := by
    refine Function.Embedding.ext fun i => Fin.ext ?_
    exact (pass.1 i).trans (R.retained i).symm
  refine ⟨eq, funext fun i => ?_⟩
  by_cases old : i ∈ range p.ordinary
  · obtain ⟨j,rfl⟩ := old
    refine (p.base j).trans ?_
    rw [eq]
    exact (R.retained_limit j).symm
  · have fresh : i ∉ range R.extension.retainedOrdinary := by rwa [← eq]
    exact (pass.2 i old).trans (R.centered i fresh).symm

theorem recover_clock (p : Retention I J) (same : p.SameStage s)
    {u : ℕ → ℕ} (ht : StrictMono t)
    (clock : ∀ a, J.index (t a) = I.index (R.extension.subsequence (u a))) :
    ∀ᶠ a in atTop, s (t a) = R.extension.subsequence (u a) ∧
      p.project (J.anchors.point (t a)) = I.anchors.point (R.extension.subsequence (u a)) ∧
      p.matchesAt (J.anchors.point (t a)) := by
  filter_upwards [ht.tendsto_atTop.eventually same.2.1,
    ht.tendsto_atTop.eventually same.2.2.1,
    ht.tendsto_atTop.eventually same.germs] with a proj index matchAt
  have eq := I.history.strict.injective (index.symm.trans (clock a))
  exact ⟨eq,proj.trans (congrArg I.anchors.point eq),matchAt.self_of_nhds⟩

#print axioms retained_limit
#print axioms passive_limit
#print axioms same_ordinary
#print axioms recover_clock

end FloorPlan
#print axioms Retention.Primitive.select_starts

end Hilbert16.CleanRoom
