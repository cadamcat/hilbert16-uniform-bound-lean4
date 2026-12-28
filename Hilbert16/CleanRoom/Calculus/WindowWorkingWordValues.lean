import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.Calculus.ZeroLeafPreparedWordTests
/-! # The finite working requests for the word values

The labels of all requested words share one lead, one angular bound,
and one lower decay exponent. Their ordinary rooms can be intersected
before the carried family is chosen.
Source: 03-separation.tex:91–112,1236–1264,1335–1392;
04-calculus.tex:95–127,245–313,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus JointGrowth
open scoped Topology
open private finite_readNegativeChild from Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

private theorem innerVerticalAt_of_smaller_angle_larger_weight (T : PacketTest F n b R)
    {θ θ' weight weight' power : ℝ} {sign : Bool} {j : Fin m} {z : ℂ}
    (inRoom : z ∈ (T.geometry.room sign j).domain) (angle : θ' ≤ θ) (side : weight ≤ weight')
    (inner : InnerVerticalAt T θ' weight' power sign j z) : InnerVerticalAt T θ weight power sign j z := by
  have rate := (T.geometry.rates_positive sign j z.re inRoom.1).le
  refine ⟨inner.1.trans (div_le_div_of_nonneg_right angle rate), inner.2.trans ?_⟩
  unfold BandDetermination.barrier
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  have scales : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·), ((T.geometry.determination sign j).scale l z).re :=
    Finset.sum_nonneg fun l hl => (T.geometry.scale_re_positive (Finset.mem_filter.mp hl).2.le inRoom).le
  linarith [mul_le_mul_of_nonneg_right side scales]

private theorem WindowNegativeLabelValuesFromWhere.resize {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    {U U' : Set (ComplexSpace n)} {jets jets' : ℕ} {side side' : ℝ} {ceil ceil' : Fin m → ℝ}
    {lead lead' angle angle' weight weight' power decay decay' : ℝ} {sign : Bool} {p : Fin m}
    {α : Space (p.val + 1)} {admission : ∀ {W : PacketRequest m n k b} {ι : Type},
      ControlledPacketTests F b W ι → (ι → Bool → Fin m → Tag) → Prop}
    (values : WindowNegativeLabelValuesFromWhere mark U jets side ceil lead angle weight power decay sign p α (C := C) admission)
    (box : U' ⊆ U) (order : jets ≤ jets') (sideLe : side ≤ side') (angles : ∀ j, ceil' j ≤ ceil j)
    (later : lead ≤ lead') (narrow : angle' ≤ angle) (heavier : weight ≤ weight') (rate : decay' ≤ decay) :
    WindowNegativeLabelValuesFromWhere mark U' jets' side' ceil' lead' angle' weight' power decay' sign p α (C := C) admission := by
  intro W jet taylor wside eps fit ι A marks controls admitted carried marked W' B E same lifts domains sides far cover
  obtain ⟨q, estimate⟩ := values W (order.trans jet) (order.trans taylor) (sideLe.trans wside)
    (fun j => (eps j).trans (angles j)) (fit.trans box) ι A marks controls admitted carried marked
    B E same lifts domains sides far cover
  refine ⟨q, fun i z hz past inner => ?_⟩
  have room : z ∈ ((B.test i).geometry.room sign p).domain := hz.1.1
  have join : 0 ≤ (B.test i).path.joinCost p z.re := joinCost_nonneg_of_mem_room _ room
  apply (estimate i z hz (by linarith)
    (innerVerticalAt_of_smaller_angle_larger_weight (B.test i) room narrow heavier inner)).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr rate) join])) (by positivity)

private theorem WindowNegativeLabelValuesFrom.resize {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    {U U' : Set (ComplexSpace n)} {jets jets' : ℕ} {side side' : ℝ} {ceil ceil' : Fin m → ℝ}
    {lead lead' angle angle' weight weight' power decay decay' : ℝ} {sign : Bool} {p : Fin m}
    {α : Space (p.val + 1)} {carrier : FamilyCarrier C}
    (values : WindowNegativeLabelValuesFrom mark U jets side ceil lead angle weight power decay sign p α carrier)
    (box : U' ⊆ U) (order : jets ≤ jets') (sideLe : side ≤ side') (angles : ∀ j, ceil' j ≤ ceil j)
    (later : lead ≤ lead') (narrow : angle' ≤ angle) (heavier : weight ≤ weight') (rate : decay' ≤ decay) :
    WindowNegativeLabelValuesFrom mark U' jets' side' ceil' lead' angle' weight' power decay' sign p α carrier :=
  WindowNegativeLabelValuesFromWhere.resize (admission := fun {_ _} A _ => carrier.Carries A)
    values box order sideLe angles later narrow heavier rate

set_option maxHeartbeats 6500000 in
/-- The selected values for the finitely many read labels have one common
room, angle, side power, rate and lead. -/
theorem exists_window_working_word_label_values_from_admission {hm : 0 < m} (Dc : DerivativeChain C hm) (N : ℕ)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (power : ℝ)
    (admission : ∀ (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N})
      {W : PacketRequest m n k b} {ι : Type}, ControlledPacketTests F b W ι → (ι → Bool → Fin m → Tag) → Prop)
    (prepare : ∀ (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N})
      (α : ReadNegativeChild Dc N w.val),
      ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
        (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
        0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere mark U jets side ceil
          lead angle weight power decay α.sign α.band α.coefficients (C := Dc.packet w.val) (admission w)) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      ∀ (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}) (α : ReadNegativeChild Dc N w.val),
        WindowNegativeLabelValuesFromWhere mark U jets side ceil lead angle weight power decay
          α.sign α.band α.coefficients (C := Dc.packet w.val) (admission w) := by
  classical
  let Word := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}
  let _ : Finite Word := (List.finite_length_le (ComplexDerivativeSlot (n + k)) N).to_subtype
  letI : ∀ w : Word, Finite (ReadNegativeChild Dc N w.val) := fun w => finite_readNegativeChild Dc N w.val
  let Label := Σ w : Word, ReadNegativeChild Dc N w.val
  have each (t : Label) := prepare t.1 t.2
  choose room order side ceil lead angle weight decay opened center ceil0 _ angle0 decay0 values using each
  let _ : Fintype Label := Fintype.ofFinite Label
  let U := ⋂ t : Label, room t
  let jets := Finset.univ.sup order
  obtain ⟨s, sideLe⟩ := (Set.finite_range side).bddAbove
  obtain ⟨L, leadLe⟩ := (Set.finite_range lead).bddAbove
  obtain ⟨A, weightLe⟩ := (Set.finite_range weight).bddAbove
  obtain ⟨θ, θ0, angleLe⟩ := exists_pos_le_on Set.finite_univ angle (fun t _ => angle0 t)
  obtain ⟨a, a0, rateLe⟩ := exists_pos_le_on Set.finite_univ decay (fun t _ => decay0 t)
  have common (j : Fin m) := exists_pos_le_on Set.finite_univ (fun t => ceil t j) (fun t _ => ceil0 t j)
  choose angles angles0 fitAngles using common
  refine ⟨U, jets, s, angles, max 0 L, θ, A, a, isOpen_iInter_of_finite opened, Set.mem_iInter.mpr center,
    angles0, le_max_left _ _, θ0, a0, ?_⟩
  intro w α
  let t : Label := ⟨w, α⟩
  exact (values t).resize (Set.iInter_subset room t) (Finset.le_sup (Finset.mem_univ t))
    (sideLe (Set.mem_range_self t)) (fun j => fitAngles j t (Set.mem_univ _))
    ((leadLe (Set.mem_range_self t)).trans (le_max_right _ _)) (angleLe t (Set.mem_univ _))
    (weightLe (Set.mem_range_self t)) (rateLe t (Set.mem_univ _))

set_option maxHeartbeats 6500000 in
/-- The selected values for the finitely many read labels have one common
room, angle, side power, rate and lead. -/
theorem exists_window_working_word_label_values_from {hm : 0 < m} (Dc : DerivativeChain C hm) (N : ℕ)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (power : ℝ)
    (carrier : ∀ w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}, FamilyCarrier (Dc.packet w.val))
    (prepare : ∀ (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N})
      (α : ReadNegativeChild Dc N w.val),
      ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
        (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
        0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFrom mark U jets side ceil
          lead angle weight power decay α.sign α.band α.coefficients (carrier w)) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      ∀ (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}) (α : ReadNegativeChild Dc N w.val),
        WindowNegativeLabelValuesFrom mark U jets side ceil lead angle weight power decay
          α.sign α.band α.coefficients (carrier w) :=
  exists_window_working_word_label_values_from_admission Dc N mark power
    (fun w {_ _} A _ => (carrier w).Carries A) prepare

#print axioms exists_window_working_word_label_values_from_admission
#print axioms exists_window_working_word_label_values_from

end Hilbert16.CleanRoom.Cleanup
