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
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ActivePrimitiveReference
import Hilbert16.CleanRoom.Tools.PrefixFreeDrift
import Hilbert16.CleanRoom.Tools.PrimitiveFlagRebase
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! Read the newly chosen flag of the active chart at the actual
primitive reference, preserving its added ordinary rows and all
its exogenous inputs. Source: `04-calculus.tex:1121–1135`,
`05-elimination.tex:593–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X D : Endpoint source}

/-- The selected flag at an earlier reference, before the relative
primitive packet test. -/
def RebasedAt (R : FloorPlan X) (h : D.Earlier X) : Prop :=
  let S := R.extension
  ∃ (u : ℕ → ℕ) (W : FlagSaturation (packetOrdinaryFlag D.field.core D.anchors))
    (g : Fin D.k ↪o Fin W.freeCount) (size : W.ordinaryCount = (S.ordinaryCount - X.n) + D.n),
    StrictMono u ∧ W.scaleCount = S.scaleCount ∧ W.freeCount = S.freeCount ∧ HEq W.signature S.signature ∧
      HEq W.oldNode S.oldNode ∧ HEq g R.free ∧ W.subsequence = D.indexAt X h ∘ S.subsequence ∘ u ∧ eligible W g ∧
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

private theorem aligned_frame_rebase (h : D.Earlier X) (same : D.frame = X.frame)
    (R : FloorPlan X) (rows : Rows R.extension (fun _ _ => True)) : R.RebasedAt h := by
  rcases D with ⟨TagD,mD,kD,nD,dD,FD,bD,YD,BD,HD⟩
  rcases X with ⟨TagX,mX,kX,nX,dX,FX,bX,YX,BX,HX⟩
  change (⟨mD,kD,FD⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨mX,kX,FX⟩ at same
  have hm := congrArg (fun e : Σ (m : ℕ) (k : ℕ), FlagSignature m k => e.1) same
  have hk := congrArg (fun e : Σ (m : ℕ) (k : ℕ), FlagSignature m k => e.2.1) same
  have hF : HEq FD FX := by cases same; rfl
  change mD = mX at hm
  change kD = kX at hk
  subst mX
  subst kX
  have hf := eq_of_heq hF
  subst FX
  let X := HX.endpoint
  let D := HD.endpoint
  change D.Earlier X at h
  change FloorPlan X at R
  let clock := D.indexAt X h ∘ R.extension.subsequence
  have hc : StrictMono clock := (Endpoint.indexAt_strictMono h).comp R.extension.strictMono
  have allowed : eligible R.extension R.free := ⟨R.preserves,R.ordinary,R.retained,R.centered,rows⟩
  have near (i : Fin kD) : Tendsto (fun q => (packetOrdinaryFlag D.field.core D.anchors).sequence.scale
        (clock q) (FD.freeNode i) - R.extension.flag.sequence.scale q (R.extension.signature.freeNode (R.free i))) atTop (𝓝 0) := by
    obtain ⟨_,_,drift⟩ := h.freeDrift
    have bound := (drift i).comp R.extension.strictMono.tendsto_atTop
    have reverse := bound.neg
    rw [neg_zero] at reverse
    refine reverse.congr fun q => ?_
    change -(X.anchors.point (R.extension.subsequence q) (Fin.natAdd X.n i) -
        D.anchors.point (D.indexAt X h (R.extension.subsequence q)) (Fin.natAdd D.n i)) = _
    have old : R.extension.flag.sequence.scale q (R.extension.signature.freeNode (R.free i)) =
        X.anchors.point (R.extension.subsequence q) (Fin.natAdd X.n i) := R.old_free q i
    have earlier : (packetOrdinaryFlag D.field.core D.anchors).sequence.scale (clock q) (FD.freeNode i) =
        D.anchors.point (clock q) (Fin.natAdd D.n i) := by
      change BD.flag.scale (clock q) (FD.freeNode i) = BD.point (clock q) (Fin.natAdd nD i)
      rw [BD.flag_scale,packet_real_free_scale]
    calc _ = D.anchors.point (clock q) (Fin.natAdd D.n i) -
        X.anchors.point (R.extension.subsequence q) (Fin.natAdd X.n i) := by simp only [clock,Function.comp_apply]; ring
      _ = _ := congrArg₂ (· - ·) earlier.symm old.symm

  exact reference_rebase R.extension (packetOrdinaryFlag D.field.core D.anchors) R.free allowed clock hc near

/-- Every numerical realization on an active block can be rebased
at its own first stage before any primitive packet is selected. -/
theorem rebase_at_first (R : FloorPlan X) (rows : Rows R.extension (fun _ _ => True)) :
    R.RebasedAt X.first_earlier_active := aligned_frame_rebase _ X.first_frame R rows

#print axioms rebase_at_first

end Hilbert16.CleanRoom.FloorPlan
