import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.ActiveFlagRebase
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorCore
import Hilbert16.CleanRoom.Tools.PrimitiveFlagRebase
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Rebase a floor on the completed ordinary coordinates

A plain exact-hit block retains the free reference values and the flag.
The eligible extension can therefore be rebased on its completed
ordinary coordinates, retaining the selected added backgrounds.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–649,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X V : Endpoint source}

/-- An eligible rebasing on the completed clock. The two flag
signatures agree, even when the ordinary coordinates have changed. -/
def CompletedRebase (R : FloorPlan X) (V : Endpoint source) (v : ℕ → ℕ) : Prop :=
  let S := R.extension
  ∃ (u : ℕ → ℕ) (W : FlagSaturation (packetOrdinaryFlag V.field.core V.anchors))
    (g : Fin V.k ↪o Fin W.freeCount)
    (size : W.ordinaryCount = (S.ordinaryCount - X.n) + V.n),
    StrictMono u ∧ W.scaleCount = S.scaleCount ∧ W.freeCount = S.freeCount ∧ HEq W.signature S.signature ∧
      HEq W.oldNode S.oldNode ∧ HEq g R.free ∧ W.subsequence = v ∘ u ∧ eligible W g ∧
    (∀ a (j : Fin W.ordinaryCount) (l : Fin S.ordinaryCount),
      j.val = l.val → j.val < S.ordinaryCount - X.n → W.flag.ordinary a j = S.flag.ordinary (u a) l) ∧
    (∀ a (j : Fin W.freeCount) (l : Fin S.freeCount), j.val = l.val → l ∉ range R.free →
      W.flag.sequence.scale a (W.signature.freeNode j) = S.flag.sequence.scale (u a) (S.signature.freeNode l)) ∧
    (∀ (i : Fin S.scaleCount), i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
      ∃ f : Space (S.ordinaryCount - X.n) → ℝ, AnalyticAt ℝ f 0 ∧
        (∀ᶠ u in 𝓝 S.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ S.flag.chart →
          S.flag.backgroundValue i (Fin.append u z) = f (additions S u)) ∧
        ∀ j : Fin W.scaleCount, j.val = i.val → ∀ᶠ u in 𝓝 W.flag.ordinaryLimit, ∀ z,
          Fin.append u z ∈ W.flag.chart → W.flag.backgroundValue j (Fin.append u z) =
            f (fun l : Fin (S.ordinaryCount - X.n) => u ⟨l.val,by omega⟩))

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common clock is unchanged on the original free
coordinates, so the existing relative ordinary rebase applies to
this actual completed chart. -/
theorem rebase_completed_of_clock (R : FloorPlan X) (B : Segment X X V)
    (plain : B.Plain) (hits : B.Hits) (v : ℕ → ℕ) (hv : StrictMono v)
    (clock : ∀ a, R.extension.subsequence a = X.indexAt V B.earlier (v a))
    (rows : Rows R.extension (fun _ _ => True)) : R.CompletedRebase V v := by
  have same : X.frame = V.frame := by
    rw [← X.first_frame,← V.first_frame,B.earlier.same_first]
  rcases X with ⟨TagX,mX,kX,nX,dX,FX,bX,YX,BX,HX⟩
  rcases V with ⟨TagV,mV,kV,nV,dV,FV,bV,YV,BV,HV⟩
  change (⟨mX,kX,FX⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨mV,kV,FV⟩ at same
  have hm := congrArg (fun e : Σ (m : ℕ) (k : ℕ), FlagSignature m k => e.1) same
  have hk := congrArg (fun e : Σ (m : ℕ) (k : ℕ), FlagSignature m k => e.2.1) same
  have hF : HEq FX FV := by cases same; rfl
  change mX = mV at hm
  change kX = kV at hk
  subst mV
  subst kV
  have hf := eq_of_heq hF
  subst FV
  let X := HX.endpoint
  let V := HV.endpoint
  change FloorPlan X at R
  have allowed : eligible R.extension R.free := ⟨R.preserves,R.ordinary,R.retained,R.centered,rows⟩
  have exactFree (q : ℕ) (i : Fin kX) :
      (packetOrdinaryFlag V.field.core V.anchors).sequence.scale (v q) (FX.freeNode i) =
        R.extension.flag.sequence.scale q (R.extension.signature.freeNode (R.free i)) := by
    have earlier := R.old_free q i
    have later : (packetOrdinaryFlag V.field.core V.anchors).sequence.scale (v q) (FX.freeNode i) =
        V.anchors.point (v q) (Fin.natAdd V.n i) := by
      change BV.flag.scale (v q) (FX.freeNode i) = BV.point (v q) (Fin.natAdd nV i)
      rw [BV.flag_scale,packet_real_free_scale]
    have read := hits.explicit (V.anchors.point (v q)) (V.anchors.admissible _) i
    have matchIndex : B.index (v q) = R.extension.subsequence q :=
      (congrFun plain.index (v q)).trans (clock q).symm
    have ex : B.input (V.anchors.point (v q)) = X.anchors.point (R.extension.subsequence q) :=
      (hits.exact_hit (v q)).trans (congrArg X.anchors.point matchIndex)
    have free : B.oldFree i = i := by rw [plain.oldFree]; rfl
    change X.field.freeInput (B.input (V.anchors.point (v q))) i =
      V.field.freeInput (V.anchors.point (v q)) (B.oldFree i) at read
    rw [ex,free] at read
    exact later.trans (read.symm.trans earlier.symm)
  have near (i : Fin kX) : Tendsto (fun q => (packetOrdinaryFlag V.field.core V.anchors).sequence.scale
        (v q) (FX.freeNode i) - R.extension.flag.sequence.scale q (R.extension.signature.freeNode (R.free i))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun q => ?_
    rw [exactFree q i,sub_self]
  exact reference_rebase R.extension (packetOrdinaryFlag V.field.core V.anchors) R.free allowed v hv near

#print axioms rebase_completed_of_clock

end Hilbert16.CleanRoom.FloorPlan
