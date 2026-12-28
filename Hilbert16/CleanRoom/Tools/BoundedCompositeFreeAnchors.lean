import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CompositeFreeAnchors
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.SingleThicknessInputMap
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The free inputs of the anchors of the bounded composite start

The plain prefix keeps its anchors. The lift keeps the free inputs of its
start anchors at its hits, and its corrections keep the inputs which its start
adds, so the plain prefix replayed on the start of the lift and followed by the
lift keeps the free inputs of the anchors. The start of the smaller block keeps
the inputs which it adds. Hence the free inputs of the anchors of the composite
start are those of the anchors of the start of the smaller block, read at the
clock of the replay.
Source: `05-elimination.tex:383–401,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The free inputs of the anchors of the composite start `J` are those of the
anchors of the start `I'` of the smaller block. -/
theorem bounded_composite_free_anchors {X W' U' D I' V' X' J : Endpoint source}
    (C : Segment X X W') (plain : C.Plain) (hits : C.Hits)
    (VV : Segment W' U' D) (keepsV : VV.CorrectionsKeepAdded)
    (liftFree : ∀ᶠ c in atTop, ∀ j : Fin U'.k,
      U'.anchors.point (U'.indexAt D VV.earlier c) (Fin.natAdd U'.n j) =
        VV.atStart (D.anchors.point c) (Fin.natAdd U'.n j))
    (B : Segment D I' V') (keepsB : B.CorrectionsKeepAdded)
    {later₁ : X'.Earlier U'} {q₁ : Retention X X'} {t₁ : ℕ → ℕ} (qs₁ : q₁.Starts t₁)
    (ins₁ : VV.retention.sameInsertion q₁)
    (clock₁ : ∀ᶠ a in atTop, t₁ (X'.indexAt U' later₁ a) = X.indexAt W' C.earlier (VV.clock a))
    {later₂ : J.Earlier I'} {q₂ : Retention X' J} {t₂ : ℕ → ℕ} (qs₂ : q₂.Starts t₂)
    (ins₂ : B.retention.sameInsertion q₂)
    (clock₂ : ∀ᶠ a in atTop, t₂ (J.indexAt I' later₂ a) = X'.indexAt D (later₁.trans VV.earlier) (B.clock a)) :
    ∀ᶠ b in atTop, ∀ (j : Fin J.k) (j' : Fin I'.k), j'.val = j.val →
      J.anchors.point (J.indexAt I' later₂ b) (Fin.natAdd J.n j) = I'.anchors.point b (Fin.natAdd I'.n j') := by
  -- the plain prefix keeps its anchors
  have keptC : ∀ᶠ c in atTop, ∀ (j : Fin X.k) (j' : Fin W'.k), j'.val = j.val →
      X.anchors.point (X.indexAt W' C.earlier c) (Fin.natAdd X.n j) = W'.anchors.point c (Fin.natAdd W'.n j') := by
    filter_upwards [plain.anchorsKept_of_hits hits] with c hc j j' hj
    rw [← hc]
    exact Endpoint.inputAt_free_at C.earlier _ j j' hj
  -- the prefix replayed on the start of the lift
  have keptX' := Segment.free_anchors_of_replay qs₁ VV keepsV ins₁ later₁ C.earlier clock₁ keptC
  -- the lift
  have keptU : ∀ᶠ c in atTop, ∀ (j : Fin U'.k) (j' : Fin D.k), j'.val = j.val →
      U'.anchors.point (U'.indexAt D VV.earlier c) (Fin.natAdd U'.n j) = D.anchors.point c (Fin.natAdd D.n j') := by
    filter_upwards [liftFree] with c hc j j' hj
    rw [hc j]
    change U'.inputAt D VV.earlier (D.anchors.point c) (Fin.natAdd U'.n j) = _
    exact Endpoint.inputAt_free_at VV.earlier _ j j' hj
  have keptD : ∀ᶠ c in atTop, ∀ (j : Fin X'.k) (j' : Fin D.k), j'.val = j.val →
      X'.anchors.point (X'.indexAt D (later₁.trans VV.earlier) c) (Fin.natAdd X'.n j) =
        D.anchors.point c (Fin.natAdd D.n j') := by
    filter_upwards [keptU, (Endpoint.indexAt_strictMono VV.earlier).tendsto_atTop.eventually keptX']
      with c hu hx j j' hj
    have hk : X'.k = U'.k := later₁.counts.2
    rw [Endpoint.indexAt_trans later₁ VV.earlier, Function.comp_apply,
      hx j (Fin.cast hk j) (by simp)]
    exact hu (Fin.cast hk j) j' (by simp [hj])
  exact Segment.free_anchors_of_replay qs₂ B keepsB ins₂ later₂ (later₁.trans VV.earlier) clock₂ keptD

#print axioms bounded_composite_free_anchors

end Hilbert16.CleanRoom
