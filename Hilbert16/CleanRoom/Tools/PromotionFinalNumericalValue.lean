import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.OpeningUnits
import Hilbert16.CleanRoom.Tools.PromotionNumericCalibration
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Exact width at the restored physically calibrated reference

The independent input point, retained scales and specified new
ordinary rows uniquely determine the triangular scale sequence.
The original entire affine logarithmic unit then has its exact
numerical value on the actual physical member. Source:
`02-flags.tex:94–158,05-elimination.tex:120–155,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G H : Endpoint source} (R : FloorPlan G)

/-- The actual new rows of the physical parent represent the
original prescribed numerical rows on the entire passive block. -/
def ReferenceRowModels (H : Endpoint source) : Prop :=
  Rows R.extension (fun i f => EndRow H (R.extension.ordinaryCount-G.n) f i.val)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- The selected physical numerical value is exact on the actual
ambient parent, not just logarithmically comparable. -/
theorem final_numerical_value (u : ℕ → ℕ) (hu : StrictMono u)
    (hm : H.m = R.extension.scaleCount) (hk : H.k = R.extension.freeCount)
    (hn : H.n = R.extension.ordinaryCount) (hd : H.d = G.d) (sig : HEq H.F R.extension.signature)
    (ordinary : ∀ᶠ a in atTop, ∀ (i : Fin H.n) (j : Fin R.extension.ordinaryCount), i.val = j.val →
      H.anchors.point a (Fin.castAdd H.k i) = R.extension.flag.ordinary (u a) j)
    (free : ∀ᶠ a in atTop, ∀ (i : Fin H.k) (j : Fin R.extension.freeCount), i.val = j.val →
      H.anchors.point a (Fin.natAdd H.n i) = R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j))
    (old : ∀ᶠ a in atTop, ∀ (j : Fin G.m) (i : Fin H.m), i.val = (R.extension.oldNode j).val →
      H.field.scale (H.anchors.point a) i = R.extension.flag.sequence.scale (u a) (R.extension.oldNode j))
    (rows : R.ReferenceRowModels H) :
    ∃ (w : StageWidth H), HEq w R.width ∧ w.Regular H ∧ w.moderateUnit H ∧ w.logRemainder H ∧
      (∀ᶠ a in atTop, w.current H (H.anchors.point a) = R.value (u a)) ∧
      ∀ᶠ a in atTop, HEq (H.anchors.flag.scale a) (R.extension.flag.sequence.scale (u a)) := by
  rcases H with ⟨U,M,K,N,d,F',c,Y,B,H⟩
  change M = R.extension.scaleCount at hm
  change K = R.extension.freeCount at hk
  change N = R.extension.ordinaryCount at hn
  change d = G.d at hd
  subst M K N d
  have eqF : F' = R.extension.signature := eq_of_heq sig
  subst F'
  have ordEq : (fun a j => B.point a (Fin.castAdd R.extension.freeCount j)) =ᶠ[atTop]
      (R.extension.flag.ordinary ∘ u) := ordinary.mono fun a ha => funext fun j => ha j j rfl
  have lim : Tendsto (fun a j => B.point a (Fin.castAdd R.extension.freeCount j)) atTop
      (𝓝 R.extension.flag.ordinaryLimit) :=
    (R.extension.flag.ordinary_converges.comp hu.tendsto_atTop).congr' ordEq.symm
  have base : c = R.extension.flag.ordinaryLimit := tendsto_nhds_unique B.ordinary_converges lim
  subst c
  have point : ∀ᶠ a in atTop, B.point a = Refinement.point R.extension (u a) := by
    filter_upwards [ordinary,free] with a ho hf
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact (ho i i rfl).trans (Fin.append_left _ _ _).symm
    · rw [Refinement.point,Fin.append_right]
      exact hf i i rfl
  have retained : ∀ᶠ a in atTop, ∀ j, B.flag.scale a (R.extension.oldNode j) =
      R.extension.flag.sequence.scale (u a) (R.extension.oldNode j) := by
    filter_upwards [old] with a ha j
    have read := ha j (R.extension.oldNode j) rfl
    change (Y 0).scale (B.point a) (R.extension.oldNode j) = _ at read
    rw [RealPacketField.scale,dite_eq_left (B.admissible a),← B.flag_scale] at read
    exact read
  have background : ∀ᶠ a in atTop, ∀ i, i ∉ range R.extension.oldNode → i ∉ range R.extension.signature.freeNode →
      B.flag.background a i = R.extension.flag.sequence.background (u a) i := by
    apply eventually_all.mpr
    intro i
    by_cases keep : i ∈ range R.extension.oldNode
    · exact Eventually.of_forall fun _ h => (h keep).elim
    by_cases dep : i ∈ range R.extension.signature.freeNode
    · exact Eventually.of_forall fun _ _ h => (h dep).elim
    obtain ⟨f,an,values,actual⟩ := rows i keep dep
    have row : RowAlong (Y 0).core (R.extension.ordinaryCount-G.n) f i := actual i rfl dep
    filter_upwards [point,row.choose_spec B,(R.extension.flag.ordinary_converges.comp hu.tendsto_atTop).eventually values] with a hp hr hv _ _
    have input : (fun j : Fin (R.extension.ordinaryCount-G.n) =>
      B.point a (Fin.castAdd R.extension.freeCount (Fin.castLE row.choose j))) =
        additions R.extension (R.extension.flag.ordinary (u a)) := by
      funext j
      rw [hp,additions_apply]
      exact Fin.append_left _ _ _
    have real := hv (R.extension.flag.sequence.scale (u a)) (R.extension.flag.selected_inside (u a))
    rw [B.flag_background, (Y 0).core.realBackground_identity,Complex.ofReal_re,hr,input,
      R.extension.flag.background_identity _ _ dep]
    exact real.symm
  have scales := R.scales_of_reference_rows u point retained background
  have log : R.width.logRemainder H.endpoint := by
    cases e : R.remainder with
    | none => exact Or.inl (by simp [FloorPlan.width,e])
    | some cv => exact Or.inr ⟨cv.1,cv.2,by simp [FloorPlan.width,e]⟩
  have moderate : R.width.moderateUnit H.endpoint := by
    rcases log with h | ⟨c,v,h⟩
    · unfold Width.moderateUnit; rw [h]; exact OpeningCharge.constant_admitted _ _ _
    · unfold Width.moderateUnit; rw [h]; exact OpeningCharge.log_admitted _ _ _ c v
  exact ⟨R.width,HEq.rfl,Width.regular_of_log _ _ log,moderate,log,
    point.and scales |>.mono (fun a h => R.current_value H a (u a) h.1 h.2),
    scales.mono fun _ h => heq_of_eq h⟩

#print axioms final_numerical_value

end Hilbert16.CleanRoom.FloorPlan
