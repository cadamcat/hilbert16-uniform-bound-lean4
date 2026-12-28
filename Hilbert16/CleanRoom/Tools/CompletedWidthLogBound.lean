import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.Separation.Flags
/-! # The scale bounds of an actually regular width -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source} {w : StageWidth X}

set_option backward.isDefEq.respectTransparency false in
/-- Every scale following a nonzero coefficient of a regular width
is bounded by a fixed multiple of one plus the absolute logarithm
of that very width, on its own actual regime. -/
theorem Regular.scale_log_tail (regular : w.Regular X) (j : Fin X.m) (nz : w.exponent j ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop, ∀ l, j ≤ l →
      X.field.scale (X.anchors.point a) l ≤ C * (1 + |Real.log (w.current X (X.anchors.point a))|) := by
  classical
  let S := orderedOfFlag X.anchors.flag
  let c : Space X.m := -w.exponent
  let support := Finset.univ.filter (fun i => c i ≠ 0)
  have nonzero : c j ≠ 0 := neg_ne_zero.mpr nz
  have hsupport : support.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero⟩⟩
  let first := support.min' hsupport
  have firstNz : c first ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hsupport)).2
  have before (i : Fin X.m) (hi : i < first) : c i = 0 := by
    by_contra active
    have mem : i ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩
    exact (not_le_of_gt hi) (support.min'_le i mem)
  have firstLe : first ≤ j := support.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero⟩)
  obtain ⟨u,positive,limit⟩ := regular.2.2
  let r (a : ℕ) := Real.log (X.history.value w.unit (X.anchors.point a))
  have rlim : Tendsto r atTop (𝓝 (Real.log u)) := (Real.continuousAt_log positive.ne').tendsto.comp limit
  have scales (a : ℕ) (i : Fin X.m) : X.field.scale (X.anchors.point a) i = S.value i a := by
    change (X.slots 0).scale (X.anchors.point a) i = S.value i a
    rw [RealPacketField.scale,dite_eq_left (X.anchors.admissible a)]
    exact (X.anchors.flag_scale a i).symm
  have eq : ∀ᶠ a in atTop, Real.log (w.current X (X.anchors.point a)) = (∑ i, c i * S.value i a) + r a := by
    filter_upwards [limit.eventually (lt_mem_nhds positive)] with a ha
    change 0 < X.history.value w.unit (X.anchors.point a) at ha
    rw [current_product,RealPacketField.monomial,exponentCoordinates_ofCoordinates,
      Real.log_mul ha.ne' (Real.exp_pos _).ne',Real.log_exp]
    simp only [c,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,r,scales,add_comm]
  have ratio := S.tendsto_affine_div_leading firstNz before (eventually_abs_bound rlim)
  have actual : Tendsto (fun a => Real.log (w.current X (X.anchors.point a)) / (c first * S.value first a)) atTop (𝓝 1) :=
    ratio.congr' (eq.mono fun a ha => by
      change _ = Real.log (w.current X (X.anchors.point a)) / (c first * S.value first a)
      rw [ha])
  have low : ∀ᶠ a in atTop, 1/2 < |Real.log (w.current X (X.anchors.point a)) / (c first * S.value first a)| := by
    have lower : (1/2 : ℝ) < |(1:ℝ)| := by norm_num
    exact actual.abs.eventually (lt_mem_nhds lower)
  have tail : ∀ᶠ a in atTop, ∀ l, first ≤ l → S.value l a ≤ S.value first a := by
    refine eventually_all.mpr fun l => ?_
    by_cases h : first < l
    · filter_upwards [(S.separated first l h).eventually (gt_mem_nhds zero_lt_one)] with a ha _
      exact ((div_lt_iff₀ (S.positive first a)).mp ha).le.trans_eq (one_mul _)
    · exact Eventually.of_forall fun a hl => le_of_eq (by rw [le_antisymm (not_lt.mp h) hl])
  let C := 2 / |c first|
  refine ⟨C,div_pos (by norm_num) (abs_pos.mpr firstNz),?_⟩
  filter_upwards [low,tail] with a ha ht l hl
  rw [abs_div,abs_mul,abs_of_pos (S.positive first a)] at ha
  have hb := (lt_div_iff₀ (mul_pos (abs_pos.mpr firstNz) (S.positive first a))).mp ha
  rw [scales]
  refine (ht l (firstLe.trans hl)).trans ?_
  unfold C
  rw [div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr firstNz)]
  nlinarith [abs_nonneg (Real.log (w.current X (X.anchors.point a)))]

#print axioms Regular.scale_log_tail

end Hilbert16.CleanRoom.Width
