import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Tools.PrimitiveOrdinaryRebase
import Hilbert16.CleanRoom.Tools.RetainedSequenceRebase
/-! The numerical extension of an active chart is based again on
its earlier primitive reference clock. The added coordinates and
their ordinary germ functions agree on the two charts.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:593–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m k n n' : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}

/-- The extension at the primitive chart on a common subsequence.
The old node and free embeddings and the new ordinary and free
reference values are fixed. The same row functions are read on
both charts. -/
def ReferenceRebase (S : FlagSaturation O) (O' : OrdinaryFlag F n') (free : Fin k ↪o Fin S.freeCount)
    (clock : ℕ → ℕ) : Prop :=
  ∃ (u : ℕ → ℕ) (W : FlagSaturation O') (g : Fin k ↪o Fin W.freeCount)
    (size : W.ordinaryCount = (S.ordinaryCount - n) + n'),
    StrictMono u ∧ W.scaleCount = S.scaleCount ∧ W.freeCount = S.freeCount ∧ HEq W.signature S.signature ∧
      HEq W.oldNode S.oldNode ∧ HEq g free ∧ W.subsequence = clock ∘ u ∧ eligible W g ∧
    (∀ a (j : Fin W.ordinaryCount) (l : Fin S.ordinaryCount),
      j.val = l.val → j.val < S.ordinaryCount - n → W.flag.ordinary a j = S.flag.ordinary (u a) l) ∧
    (∀ a (j : Fin W.freeCount) (l : Fin S.freeCount), j.val = l.val → l ∉ range free →
      W.flag.sequence.scale a (W.signature.freeNode j) = S.flag.sequence.scale (u a) (S.signature.freeNode l)) ∧
    (∀ (i : Fin S.scaleCount), i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
      ∃ f : Space (S.ordinaryCount - n) → ℝ, AnalyticAt ℝ f 0 ∧
        (∀ᶠ u in 𝓝 S.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ S.flag.chart →
          S.flag.backgroundValue i (Fin.append u z) = f (additions S u)) ∧
        ∀ j : Fin W.scaleCount, j.val = i.val → ∀ᶠ u in 𝓝 W.flag.ordinaryLimit, ∀ z,
          Fin.append u z ∈ W.flag.chart → W.flag.backgroundValue j (Fin.append u z) =
            f (fun l : Fin (S.ordinaryCount - n) => u ⟨l.val,by omega⟩))

private theorem convergent_bound {d : ℕ} {f : ℕ → Space d} {lim : Space d}
    (h : Tendsto f atTop (𝓝 lim)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a i, |f a i| ≤ K := by
  obtain ⟨K,bound⟩ := (isBounded_range_of_tendsto _ h).exists_norm_le
  refine ⟨max K 0,le_max_right _ _,fun a i => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (f a) i).trans ((bound _ (mem_range_self a)).trans (le_max_left _ _))

/-- Bounded free displacement is enough to reconstruct the eligible
saturation at the earlier reference. This assertion concerns the
flag and not the subsequent selected primitive packet test. -/
theorem reference_rebase (S : FlagSaturation O) (O' : OrdinaryFlag F n')
    (free : Fin k ↪o Fin S.freeCount) (allowed : eligible S free)
    (clock : ℕ → ℕ) (hc : StrictMono clock)
    (near : ∀ i, Tendsto (fun q => O'.sequence.scale (clock q) (F.freeNode i) -
      S.flag.sequence.scale q (S.signature.freeNode (free i))) atTop (𝓝 0)) :
    ReferenceRebase S O' free clock := by
  obtain ⟨keep,ord,retain,center,rows⟩ := allowed
  let shift (q : ℕ) : Space k := fun i => O'.sequence.scale (clock q) (F.freeNode i) -
    S.flag.sequence.scale q (S.signature.freeNode (free i))
  have conv : Tendsto shift atTop (𝓝 0) := tendsto_pi_nhds.mpr near
  obtain ⟨E,E0,near'⟩ := convergent_bound conv
  obtain ⟨M,M0,bg⟩ := convergent_bound S.flag.sequence.background_converges
  obtain ⟨M',M'0,bg'⟩ := convergent_bound O'.sequence.background_converges
  obtain ⟨s,Q,hs,sat,old,oldBg,newFree,newBg⟩ := rebase_scales S free keep O'.sequence clock E (max M M') E0
    (M0.trans (le_max_left _ _)) near' (fun a i => (bg a i).trans (le_max_left _ _))
    (fun a i => (bg' (clock a) i).trans (le_max_right _ _))
  obtain ⟨t,W,g,size,ht,nodes,frees,signature,node,freeEq,clockEq,eligible,ordinary,freeValues,rowEq⟩ :=
    rebase_ordinary S O' free keep retain center rows s clock hs hc Q sat old oldBg newFree newBg
  exact ⟨s ∘ t,W,g,size,hs.comp ht,nodes,frees,signature,node,freeEq,clockEq,eligible,ordinary,freeValues,rowEq⟩

#print axioms reference_rebase

end Hilbert16.CleanRoom.FloorPlan
