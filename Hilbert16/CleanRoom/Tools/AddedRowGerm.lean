import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The common germ on the added ordinary variables

Two analytic descriptions of the same inserted background on the
flag chart have identical germs on the added ordinary block. The
ordinary reference set is open, and the added variables are centered.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:1038–1051`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}

/-- The extra ordinary row germ is uniquely determined by the actual
flag chart, even when its selected reference sequence alone would not
uniquely determine an analytic function. -/
theorem added_row_germ_unique (R : FloorPlan X) (i : Fin R.extension.scaleCount)
    {f g : Space (R.extension.ordinaryCount-X.n) → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (left : ∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
      R.extension.flag.backgroundValue i (Fin.append u z) = f (additions R.extension u))
    (right : ∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
      R.extension.flag.backgroundValue i (Fin.append u z) = g (additions R.extension u)) :
    f =ᶠ[𝓝 (0 : Space (R.extension.ordinaryCount-X.n))] g := by
  let S := R.extension
  let L := S.ordinaryCount-X.n
  have fa : AnalyticAt ℝ (f ∘ additions S) S.flag.ordinaryLimit :=
    hf.comp_of_eq ((additions S).analyticAt _) R.additions_zero
  have ga : AnalyticAt ℝ (g ∘ additions S) S.flag.ordinaryLimit :=
    hg.comp_of_eq ((additions S).analyticAt _) R.additions_zero
  have lifted : f ∘ additions S =ᶠ[𝓝 S.flag.ordinaryLimit] g ∘ additions S := by
    apply germ_of_flag S.flag fa ga
    filter_upwards [left,right] with u hu hv z inside
    exact (hu z inside).symm.trans (hv z inside)
  let embed (t : Space L) (j : Fin S.ordinaryCount) : ℝ :=
    if h : j.val < L then t ⟨j.val,h⟩ else 0
  let insert (t : Space L) := S.flag.ordinaryLimit + embed t
  have continuousEmbed : Continuous embed := by
    apply continuous_pi
    intro j
    by_cases h : j.val < L
    · simpa only [embed,dif_pos h] using (continuous_apply (⟨j.val,h⟩ : Fin L) : Continuous (fun t : Space L => t ⟨j.val,h⟩))
    · simpa only [embed,dif_neg h] using (continuous_const : Continuous (fun _ : Space L => (0 : ℝ)))
  have continuousInsert : Continuous insert := continuous_const.add continuousEmbed
  have base : insert 0 = S.flag.ordinaryLimit := by
    funext j
    simp [insert,embed]
  have tend : Tendsto insert (𝓝 (0 : Space L)) (𝓝 S.flag.ordinaryLimit) := by
    rw [← base]
    exact continuousInsert.continuousAt
  have retraction (t : Space L) : additions S (insert t) = t := by
    rw [show insert t = S.flag.ordinaryLimit + embed t from rfl, map_add,R.additions_zero,zero_add]
    funext j
    rw [additions_apply]
    change (if h : (Fin.castLE (Nat.sub_le S.ordinaryCount X.n) j).val < L then _ else 0) = _
    have hj : j.val < L := j.isLt
    simp [Fin.val_castLE,hj]
  filter_upwards [tend.eventually lifted] with t equal
  change f (additions S (insert t)) = g (additions S (insert t)) at equal
  rwa [retraction t] at equal

#print axioms added_row_germ_unique

end Hilbert16.CleanRoom.FloorPlan
