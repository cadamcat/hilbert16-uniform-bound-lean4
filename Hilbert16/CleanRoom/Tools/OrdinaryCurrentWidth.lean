import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryVariation
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedSection
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.Tools.PhysicalTaylorNormalization
import Hilbert16.CleanRoom.Tools.PhysicalWidthCalibration
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The width at actual ordinary variations of a thickness replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D Q Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

set_option maxHeartbeats 6000000 in
/-- The current and center monomial widths have ratio tending to
one at every ordinary variation of an actual paired replay. The
variation comparison is evaluated in the current width itself. -/
theorem ordinary_current_width_ratio (calculus : Packages.FormulaPacketClosure source)
    (h : I.Earlier Q) (tail : Q.Earlier Z) (time : ℕ → ℕ)
    (opening : R.openingEquation h time) (one : R.mode.power=1)
    (pure : R.width.unit = .const 1) (p : CommonInputs D Q R.mode.fresh)
    (proj : CommonInputs J I 1) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (fixed : tail.fixedFree)
    {s : ℕ → ℕ} (track : Tracks D.anchors.point D.b (p.project ∘ Q.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (Q.anchors.point i) ∈ D.field.core.realDomain)
    (cmp : R.ordinaryInputs h C.earlier p proj 3) :
    let x := I.inputAt Z (h.trans tail) ∘ Z.anchors.point
    let y := J.inputAt D C.earlier ∘ p.project ∘ Q.inputAt Z tail ∘ Z.anchors.point
    Tendsto (fun a => R.width.current I (I.inputAt J R.augmented.2.2.2.1 (y a)) /
      R.width.current I (x a)) atTop (𝓝 1) := by
  dsimp only
  let g := h.trans tail
  let x := I.inputAt Z g ∘ Z.anchors.point
  let v := Q.inputAt Z tail ∘ Z.anchors.point
  let y := J.inputAt D C.earlier ∘ p.project ∘ v
  let σ := R.width.current I ∘ x
  let x₀ := transverseCenter R.augmented.transverseIndex ∘ x
  have cur : R.currentPower g = σ := by
    funext a
    simp [LiftRequest.currentPower,LiftRequest.widthPower,one,σ,x]
  obtain ⟨decay,pos,K,size⟩ := opening.current calculus tail
  rw [cur] at decay pos size
  have hK : 0 < max K 1 := zero_lt_one.trans_le (le_max_right _ _)
  have size' : ∀ᶠ a in atTop, dist (x₀ a) (x a) ≤ max K 1 * σ a := by
    filter_upwards [size,pos] with a ha hp
    apply (dist_pi_le_iff (by positivity)).mpr
    intro j
    change dist (transverseCenter R.augmented.transverseIndex (x a) j) (x a j) ≤ _
    by_cases eq : j = R.augmented.transverseIndex
    · subst j
      rw [transverseCenter,Function.update_self,Real.dist_eq,zero_sub,abs_neg]
      exact ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
    · rw [transverseCenter,Function.update_of_ne eq,dist_self]
      positivity
  have free : ∀ᶠ a in atTop, x₀ a ∈ frozenSlice id x a := by
    refine Eventually.of_forall fun a j => ?_
    have ne : Fin.natAdd I.n j ≠ R.augmented.transverseIndex := by
      intro eq
      have val := congrArg Fin.val eq
      change I.n+j.val=J.n at val
      have dim := R.augmented.1
      omega
    exact Function.update_of_ne ne _ _
  have small : Tendsto (fun a => x₀ a-x a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using decay.const_mul (max K 1))
    filter_upwards [size'] with a ha
    exact ha
  have physRatio := R.regular.ratio_of_bounded_displacement calculus g.tracks_anchors
    (Eventually.of_forall fun a => g.inside _ (Z.anchors.admissible a)) free small pos hK size'
  obtain ⟨tr,dom⟩ := fixed.projection track inside
  have Jtrack := C.earlier.tracks tr dom
  have Jinside := dom.mono fun _ ha => C.earlier.inside _ ha
  have move := cmp Z tail fixed
  rw [cur] at move
  have fixedJ : ∀ᶠ a in atTop, proj.project (x a) ∈ frozenSlice id y a := by
    refine Eventually.of_forall fun a j => ?_
    have same := proj.free.symm.trans (Endpoint.inputAt_free h).choose
    change proj.project (I.inputAt Z g (Z.anchors.point a)) (Fin.natAdd J.n j) =
      J.inputAt D C.earlier (p.project (v a)) (Fin.natAdd J.n j)
    rw [show I.inputAt Z g (Z.anchors.point a) = I.inputAt Q h (v a) from congrFun (Endpoint.inputAt_trans h tail) _]
    rw [projected_free h proj _ _ same,selected_free C.earlier p _ _ same]
  have same := (R.augmented.2.2.2.1.current.choose).symm
  let ν : Space J.m := R.width.exponent ∘ Fin.cast same.symm
  have hn : 0 ≤ exponentOfCoordinates J.m ν :=
    exponent_nonnegative_cast same _ R.width.strict.le
  obtain ⟨ok,positive⟩ := J.nonnegative_packet calculus ν hn
  have moved := J.ordinary_variation Jtrack Jinside decay pos fixedJ move (.monomial ν) ok positive
  have monoRead (t : Space (J.n+J.k)) : J.history.value (.monomial ν) t =
      monomialValue J.field ν t := rfl
  have centerRead (t : Space (J.n+J.k)) (ht : t ∈ J.field.core.realDomain) :
      monomialValue J.field ν t = R.width.current I (I.inputAt J R.augmented.2.2.2.1 t) := by
    rw [Width.current_of_pure pure]
    exact R.augmented.2.2.2.1.monomial_back same.symm _ _ ht
  have err : ∀ᶠ a in atTop, |R.width.current I (x₀ a) -
      R.width.current I (I.inputAt J R.augmented.2.2.2.1 (y a))| ≤ σ a^2 := by
    filter_upwards [moved,Jinside] with a ha hy
    have read := centerRead (proj.project (x a)) ha.1
    have eq := R.augmented.inputAt_project proj lower R.augmented.transverseIndex rfl (x a)
    rw [eq] at read
    have b := ha.2
    change |J.history.value (.monomial ν) (proj.project (x a)) - J.history.value (.monomial ν) (y a)| ≤ σ a^2 at b
    rw [monoRead,monoRead,read,centerRead (y a) hy] at b
    exact b
  have zero : Tendsto (fun a => (R.width.current I (I.inputAt J R.augmented.2.2.2.1 (y a)) -
      R.width.current I (x₀ a))/σ a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ decay
    filter_upwards [err,pos] with a ha hp
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,abs_sub_comm,div_le_iff₀ hp]
    simpa only [pow_two] using ha
  have result := zero.add physRatio
  rw [zero_add] at result
  exact result.congr fun a => by
    change (_ - _)/σ a + _ / σ a = _ / σ a
    rw [← add_div,sub_add_cancel]

#print axioms ordinary_current_width_ratio

end Hilbert16.CleanRoom.LiftRequest
