import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowScales
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationNumerics.MonomialTools
/-! # Exact calibration from the retained coordinates and passive rows

At the desired physical reference, the old scales and all
independent free coordinates are fixed. The new dependent scales
are uniquely determined by the prescribed passive row values.
The calibrated scalar is thus exactly the selected numerical value.
Source: `02-flags.tex:120–158`, `05-elimination.tex:383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics Hilbert16.EliminationCharts

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} (R : FloorPlan I)
  {Y : Fin (I.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- The selected independent point, exact retained scales and new
background values determine the entire scale sequence at the actual
retested physical reference. The comparison only needs to hold
on one common tail. -/
theorem scales_of_reference_rows (u : ℕ → ℕ)
    (points : ∀ᶠ a in atTop, B.point a = Refinement.point R.extension (u a))
    (old : ∀ᶠ a in atTop, ∀ i, B.flag.scale a (R.extension.oldNode i) =
      R.extension.flag.sequence.scale (u a) (R.extension.oldNode i))
    (background : ∀ᶠ a in atTop, ∀ i, i ∉ range R.extension.oldNode → i ∉ range R.extension.signature.freeNode →
      B.flag.background a i = R.extension.flag.sequence.background (u a) i) :
    ∀ᶠ a in atTop, B.flag.scale a = R.extension.flag.sequence.scale (u a) := by
  let S := R.extension
  filter_upwards [points,old,background] with a point keep bg
  funext i
  suffices ∀ l : Fin S.scaleCount, i ≤ l → B.flag.scale a l = S.flag.sequence.scale (u a) l from this i le_rfl
  apply downward_induction i (fun l => B.flag.scale a l = S.flag.sequence.scale (u a) l)
  intro j _ ih
  by_cases retained : j ∈ range S.oldNode
  · obtain ⟨l,rfl⟩ := retained
    exact keep l
  by_cases free : j ∈ range S.signature.freeNode
  · obtain ⟨l,rfl⟩ := free
    rw [B.flag_scale,packet_real_free_scale,point]
    exact Fin.append_right _ _ _
  apply Real.log_injOn_pos (B.flag.positive a j) (S.flag.sequence.positive _ _)
  rw [B.flag.exact_dependency _ _ free,S.flag.sequence.exact_dependency _ _ free,bg j retained free]
  refine congrArg (· + S.flag.sequence.background (u a) j) (Finset.sum_congr rfl fun l _ => ?_)
  rcases le_or_gt l j with low | high
  · rw [S.signature.triangular j l low,zero_mul,zero_mul]
  · rw [ih l high]

/-- The original physical numerical scalar is recovered exactly
at any selected retest with the same independent coordinates and
new dependent rows. -/
theorem width_of_reference_rows (u : ℕ → ℕ)
    (points : ∀ᶠ a in atTop, B.point a = Refinement.point R.extension (u a))
    (old : ∀ᶠ a in atTop, ∀ i, B.flag.scale a (R.extension.oldNode i) =
      R.extension.flag.sequence.scale (u a) (R.extension.oldNode i))
    (background : ∀ᶠ a in atTop, ∀ i, i ∉ range R.extension.oldNode → i ∉ range R.extension.signature.freeNode →
      B.flag.background a i = R.extension.flag.sequence.background (u a) i) :
    ∀ᶠ a in atTop, R.width.current H.endpoint (B.point a) = R.value (u a) := by
  filter_upwards [points,R.scales_of_reference_rows u points old background] with a hp hs
  exact R.current_value H a (u a) hp hs

#print axioms scales_of_reference_rows
#print axioms width_of_reference_rows

end Hilbert16.CleanRoom.FloorPlan
