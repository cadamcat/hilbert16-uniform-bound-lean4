import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSamples
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowScales
import Hilbert16.CleanRoom.Tools.MatchedSignedChart
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The initial chart on its common completed reference sequence

The passive added block and the retained original inputs determine
the reference input exactly. Added row germs determine every scale
on that same clock. All regular multiplier choices then refer to
this one actual chart. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:593–605,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source} {R : FloorPlan X} {r : ℕ → ℕ}
  {Y : Fin (X.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory source Y B} {p : Retention X H.endpoint}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected reference point, scale and realized width follow
from the exact old hit and all the added input readings. -/
theorem reference_chart_values (hr : StrictMono r) (chron : p.chronological (R.extension.subsequence ∘ r))
    (node : p.node = R.extension.oldNode) (free : p.free = R.free) (ord : p.ordinary = R.extension.retainedOrdinary)
    (added : R.addedRows (Y 0).core)
    (small : ∀ᶠ a in atTop, ∀ j, j ∉ range p.ordinary →
      B.point a (Fin.castAdd R.extension.freeCount j) = R.extension.flag.ordinary (r a) j)
    (large : ∀ᶠ a in atTop, ∀ j, j ∉ range p.free →
      B.point a (Fin.natAdd R.extension.ordinaryCount j) = R.extension.flag.sequence.scale (r a) (R.extension.signature.freeNode j)) :
    (∀ᶠ a in atTop, B.point a = Refinement.point R.extension (r a)) ∧
    (∀ᶠ a in atTop, B.flag.scale a = R.extension.flag.sequence.scale (r a)) ∧
    R.width.Regular H.endpoint ∧
    ∀ᶠ a in atTop, R.width.current H.endpoint (B.point a) = R.value (r a) := by
  have point : ∀ᶠ a in atTop, B.point a = Refinement.point R.extension (r a) := by
    filter_upwards [chron.1.2.1,small,large] with a hit bounded unbounded
    exact point_eq free ord a (r a) hit bounded unbounded
  have old : ∀ᶠ a in atTop, ∀ i : Fin X.m,
      B.flag.scale a (R.extension.oldNode i) = R.extension.flag.sequence.scale (r a) (R.extension.oldNode i) := by
    filter_upwards [chron.1.2.1,chron.1.germs] with a hit same
    exact scale_eq node a (r a) hit same.self_of_nhds
  have scales : ∀ᶠ a in atTop, B.flag.scale a = R.extension.flag.sequence.scale (r a) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (point.and old)
    let t (a : ℕ) := a+N
    have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
    have tail := added_scales (hr.comp ht) (reindex B t ht) added
      (fun a => (hN (t a) (Nat.le_add_left N a)).1)
      (Eventually.of_forall fun a => (hN (t a) (Nat.le_add_left N a)).2)
    obtain ⟨M,hM⟩ := eventually_atTop.mp tail
    refine eventually_atTop.mpr ⟨M+N,fun a ha => ?_⟩
    have eq := hM (a-N) (by omega)
    have back : t (a-N) = a := by
      change a-N+N=a
      omega
    change B.flag.scale (t (a-N)) = R.extension.flag.sequence.scale (r (t (a-N))) at eq
    rwa [back] at eq
  have reg := Width.regular_of_log H.endpoint R.width (R.width_logRemainder H)
  refine ⟨point,scales,reg,?_⟩
  filter_upwards [point,scales] with a hpoint hscale
  exact R.current_value H a (r a) hpoint hscale

#print axioms reference_chart_values

end Hilbert16.CleanRoom.FloorPlan
