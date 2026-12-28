import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.PhysicalSampleWidth
import Hilbert16.CleanRoom.Tools.PhysicalTaylorJetRead
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The control width from the actual bounded Taylor value -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y W U E : Endpoint source}
  {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}

/-- The limit of the actual normalized Taylor value supplies
the uniform numerical comparison used to weaken the prefix width. -/
theorem physical_sample_width_of_limit (calculus : Packages.FormulaPacketClosure source)
    (order : leadingOrder X i p) (hp : 0 < p)
    (ax : axis X i p Y z) (prior : Y.Earlier W)
    (C : Segment X X W) (plain : C.Plain) (Ch : C.Hits)
    (V : Segment W U E) (Vh : V.Hits)
    (w : StageWidth U) (pure : w.unit = .const 1) (σ : ℕ → ℝ)
    (positive : ∀ a, 0 < σ a) (decay : Tendsto σ atTop (𝓝 0))
    (width : Tendsto (fun a => w.current U (V.atStart (E.anchors.point a)) / σ a) atTop (𝓝 1))
    (f : Space (E.n+E.k) → ℝ) (c : ℝ)
    (identity : ∀ x ∈ E.field.core.realDomain, f x =
      (Y.slots (Fin.last Y.d)).value (Y.inputAt W prior (V.input x)) /
        w.current U (V.atStart x)^p)
    (lim : Tendsto (fun a => f (E.anchors.point a)) atTop (𝓝 c)) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ a in atTop,
      (min 1 |X.samples i (C.index (V.index a))|)^N ≤ σ a := by
  let K := |c|+1
  have pos : 0 < K := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  apply physical_sample_width calculus order hp ax prior C plain Ch V Vh w pure σ positive decay width K pos
  filter_upwards [lim.abs.eventually (gt_mem_nhds (lt_add_one |c|))] with a ha
  rw [← identity _ (E.anchors.admissible a)]
  exact ha.le

#print axioms physical_sample_width_of_limit

end Hilbert16.CleanRoom.InductionCases
