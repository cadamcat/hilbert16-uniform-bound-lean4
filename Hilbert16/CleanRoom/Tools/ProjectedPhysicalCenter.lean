import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.PhysicalSelectedCenter
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The physical chart of a projected center

The physical chart and its ordinary zero section keep the original
derivative axis at the selected reference points. Source: `05-elimination.tex:383–401,710–748,818–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The chosen ambient physical chart and its actual zero section. -/
structure ProjectedPhysicalCenter (X Z : Endpoint source) (clock : ℕ → ℕ) (w : ℕ → ℝ) where
  ambient : Endpoint source
  lower : Endpoint source
  segment : Segment X X ambient
  zeroSection : SectionOf ambient lower
  plain : segment.Plain
  hits : segment.Hits
  structural : ∀ c ∈ segment.changes, c.Structural
  selection : ℕ → ℕ
  strict : StrictMono selection
  time : segment.index = clock ∘ selection
  fields : Z.SelectedFields lower selection
  width : ∀ a, ambient.anchors.point a zeroSection.transverseIndex = w (selection a)

/-- The selected physical section has the actual original derivative
axis and the complete unmodified regular equation prefix. -/
def ProjectedPhysicalCenter.AxisOn {X Z : Endpoint source} {clock : ℕ → ℕ} {w : ℕ → ℝ}
    (H : ProjectedPhysicalCenter X Z clock w) (i : Fin (X.d+1)) (r : ℕ)
    (j : Fin (Z.d+1)) (l : ℕ) (s : ℕ → ℕ) (hs : StrictMono s) (t : ℕ → ℕ) : Prop :=
  let Z' := Z.select s hs
  Z'.SelectedFields H.lower t ∧
  ∃ (Y W J : Endpoint source) (z : Fin Y.n) (start : Y.Earlier W)
    (step : W.Earlier J) (pick : J.Earlier Z') (physical : W.Earlier H.ambient),
    axis X i r Y z ∧ SectionOf W J ∧ W.SameCalculatedFields H.ambient ∧
    HEq (W.inputAt H.ambient physical) (id : Space (W.n+W.k) → Space (W.n+W.k)) ∧
    (∃ tail : List Instruction, Z'.instructions = J.instructions ++ tail ∧ ∀ c ∈ tail, c = .select) ∧
    ∃ (b : Space J.n) (u : Space 1), Y.n = J.n+1 ∧ j.val = Y.d+1 ∧
      W.instructions = Y.instructions ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last J.n))^[r-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J.n+1) Y.m Y.k)) ∧
      H.ambient.instructions = W.instructions ++ [.select,.select,.adjust]

def ProjectedPhysicalCenter.HasAxis {X Z : Endpoint source} {clock : ℕ → ℕ} {w : ℕ → ℝ}
    (H : ProjectedPhysicalCenter X Z clock w) (i : Fin (X.d+1)) (r : ℕ)
    (j : Fin (Z.d+1)) (l : ℕ) : Prop :=
  ∃ (s t : ℕ → ℕ) (hs : StrictMono s), StrictMono t ∧ H.selection = s ∘ t ∧ H.AxisOn i r j l s hs t

end Hilbert16.CleanRoom.InductionCases
