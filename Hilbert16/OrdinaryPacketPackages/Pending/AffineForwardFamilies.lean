import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RequirementMapMono
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Plans
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Targets
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Pending.AffineJoinItemFit
import Hilbert16.OrdinaryPacketPackages.Pending.AffineJoinRequirementFit
import Hilbert16.OrdinaryPacketPackages.Pending.AffinePullItemFit
import Hilbert16.OrdinaryPacketPackages.Pending.AffinePullRequirementFit
import Hilbert16.OrdinaryPacketPackages.Pending.AffineRebase
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.Retest.FormalArray
/-! # Forward family clauses of the affinely transported packet -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

private def pullSelectedFamily (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily P.data.availability
      P.data.uniform_forward_anchors.rateConstant R) :
    SelectedHistoryFamily (pullDatumAvailability b c L P P.data.availability)
      P.data.uniform_forward_anchors.rateConstant (pullRequest b c L R) := by
  refine {
    family := pullControlled b c L S.family
    evaluation := fun q => pullEvaluation b c L (S.evaluation q)
    bounds := pullBounds b c L S.bounds
    history := S.history
    request := ?_
    tests := ?_
    lifts := ?_
    forward := ?_
    clock_split := ?_
    controls := ?_
    anchors_far := ?_
    rate := ?_ }
  · intro q
    change pullRequest b c L ((P.data.availability.state (S.history q)).request) = _
    rw [S.request q]
  · intro q
    change HEq (pullPacketTest b c L ((P.data.availability.state (S.history q)).family.test ()))
      (pullPacketTest b c L (S.family.test q))
    exact heq_pullPacketTest b c L (S.request q) (S.tests q)
  · intro q
    change (pullEvaluation b c L ((P.data.availability.state (S.history q)).evaluation ())).lift = _
    simpa only [pullEvaluation] using S.lifts q
  · simpa [ControlledPacketTests.UniformClockFreeThresholds, pullControlled, pullPacketTest,
      pullRequest, requestWithRoom]
      using S.forward
  · exact S.clock_split
  · refine {
      start := S.controls.start
      start_bound := ?_
      path_bound := ?_
      polylogPower := S.controls.polylogPower
      polylog_bound := ?_
      bufferPower := S.controls.bufferPower
      buffer_bound := ?_
      sideWeight := S.controls.sideWeight
      side_weight_bound := ?_
      epsilon := S.controls.epsilon
      epsilon_positive := ?_
      epsilon_fixed := ?_ }
    · intro q
      simpa [pullControlled, pullPacketTest, pullRequest, requestWithRoom]
        using S.controls.start_bound q
    · intro q
      simpa [pullControlled, pullPacketTest, pullRequest, requestWithRoom]
        using S.controls.path_bound q
    · intro q
      simpa [pullControlled, pullPacketTest] using S.controls.polylog_bound q
    · intro q
      simpa [pullControlled, pullPacketTest] using S.controls.buffer_bound q
    · intro q
      simpa [pullControlled, pullPacketTest] using S.controls.side_weight_bound q
    · exact S.controls.epsilon_positive
    · intro q j
      simpa [pullControlled, pullPacketTest] using S.controls.epsilon_fixed q j
  · exact S.anchors_far
  · exact S.rate

private theorem pullSelectedFamily_test_heq (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b} {R' : PacketRequest m n k c}
    (S : SelectedHistoryFamily P.data.availability
      P.data.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily (pullDatumAvailability b c L P P.data.availability)
      P.data.uniform_forward_anchors.rateConstant R')
    (hh : ∀ q, S'.history q = S.history q) (q : ℕ) :
    HEq (pullPacketTest b c L (S.family.test q)) (S'.family.test q) := by
  have h0 := heq_pullPacketTest b c L (S.request q) (S.tests q)
  have h1 := S'.tests q
  rw [hh q] at h1
  change HEq (pullPacketTest b c L
    ((P.data.availability.state (S.history q)).family.test ())) (S'.family.test q) at h1
  exact h0.symm.trans h1

private theorem pullSelectedFamily_lift_eq (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b} {R' : PacketRequest m n k c}
    (S : SelectedHistoryFamily P.data.availability
      P.data.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily (pullDatumAvailability b c L P P.data.availability)
      P.data.uniform_forward_anchors.rateConstant R')
    (hh : ∀ q, S'.history q = S.history q) (q : ℕ) :
    (S'.evaluation q).lift = (S.evaluation q).lift := by
  have h1 := S'.lifts q
  rw [hh q] at h1
  change (pullEvaluation b c L
      ((P.data.availability.state (S.history q)).evaluation ())).lift =
    (S'.evaluation q).lift at h1
  have h0 := S.lifts q
  exact h1.symm.trans h0

private theorem packetTest_workingAnchor_heq {b' : Space n} {R : PacketRequest m n k b'}
    {T T' : PacketTest F n b' R} (h : HEq T T') :
    T.workingAnchor = T'.workingAnchor := by
  exact congrArg PacketTest.workingAnchor (eq_of_heq h)

private def pullRegimeBack (P : AffineDatumSource Tag F n b)
    (A : PacketRegimeWitness (affineCore b c L P.core)) : PacketRegimeWitness P.core where
  point q := affinePacketInput k b c L (A.point q)
  admissible q := A.admissible q
  ordinary_converges := by
    have h := (affineOrdinaryMap_continuous b c L).tendsto c
    rw [affineOrdinaryMap_base] at h
    exact (h.comp A.ordinary_converges).congr fun q =>
      (affinePacketInput_ordinary_block (b := b) (c := c) (L := L) (A.point q)).symm
  flag := A.flag
  flag_saturated := A.flag_saturated
  flag_scale q i := by
    rw [A.flag_scale q i]
    change Real.exp ((affineRepresentativeAt
      (P.core.realLogarithm (affinePacketInput k b c L (A.point q)) (A.admissible q) i)).value.re) = _
    rw [affineRepresentativeAt_value]
  flag_background q i := by
    rw [A.flag_background q i]
    change (affineRepresentativeAt
      (P.core.realBackground (affinePacketInput k b c L (A.point q)) (A.admissible q) i)).value.re = _
    rw [affineRepresentativeAt_value]

private theorem laterRequestExtension_trans {R S T : PacketRequest m n k b}
    (hRS : LaterRequestExtension R S) (hST : LaterRequestExtension S T) :
    LaterRequestExtension R T := by
  rcases hRS with ⟨hRS, heRS, hbRS, hsRS, hcRS, hnRS, tRS⟩
  rcases hST with ⟨hST, heST, hbST, hsST, hcST, hnST, tST⟩
  refine ⟨refines_trans hRS hST, ?_, ?_, ?_, ?_, ?_,
    fun t ht hj => tRS t (tST t ht (hRS.2.1 hj)) hj⟩
  · intro j hj
    exact le_trans (heRS j hj) (heST j (hRS.2.1 hj))
  · intro q hq
    exact hbST q (hbRS q hq)
  · exact le_trans hsST hsRS
  · exact le_trans hcRS hcST
  · intro r hrT hrR j hj l hl
    by_cases hrS : r ∈ S.normalizations
    · exact hnRS r hrS hrR j hj l hl
    · exact hnST r hrT hrS j (hRS.2.1 hj) l hl

private theorem affineOrdinaryMap_inverse_real (t : Space n) :
    affineOrdinaryMap b c L (affineOrdinaryMap c b L.symm t) = t := by
  have h : (fun j => (affineOrdinaryMap b c L (affineOrdinaryMap c b L.symm t) j : ℂ)) =
      fun j => (t j : ℂ) := by
    rw [← complexAffineOrdinary_real b c L, ← complexAffineOrdinary_real c b L.symm]
    exact complexAffineOrdinary_right_inv b c L (fun j => (t j : ℂ))
  exact funext fun j => by exact_mod_cast congrFun h j

private def affineOldConstraint {p : ℕ} (M : Fin p → Fin n → ℝ) : Fin p → Fin n → ℝ :=
  fun e j => ∑ i, M e i * L.symm (Pi.single j 1) i

private theorem affine_constraint_sum {p : ℕ} (M : Fin p → Fin n → ℝ)
    (v : ComplexSpace n) (e : Fin p) :
    ∑ i, (M e i : ℂ) * (complexAffineOrdinary c b L.symm v i - (c i : ℂ)) =
      ∑ j, (affineOldConstraint L M e j : ℂ) * (v j - (b j : ℂ)) := by
  have hb : ∀ i, (((L.symm b) i : ℝ) : ℂ) =
      ∑ j, ((L.symm (Pi.single j 1) i : ℝ) : ℂ) * (b j : ℂ) := by
    intro i
    rw [show L.symm b i = L.symm.toContinuousLinearMap b i from rfl, clm_apply_eq_sum]
    push_cast
    rfl
  have hin : ∀ i, complexAffineOrdinary c b L.symm v i - (c i : ℂ) =
      ∑ j, ((L.symm (Pi.single j 1) i : ℝ) : ℂ) * (v j - (b j : ℂ)) := by
    intro i
    simp only [mul_sub, Finset.sum_sub_distrib, ← hb i]
    simp only [complexAffineOrdinary, Pi.add_apply, complexOrdinaryLinear_apply, Pi.sub_apply,
      Complex.ofReal_sub, ContinuousLinearEquiv.coe_coe]
    ring
  simp only [hin, Finset.mul_sum, affineOldConstraint, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem affine_constraint_iff {p : ℕ} (M : Fin p → Fin n → ℝ) (v : ComplexSpace n) :
    OrdinaryConstraint c M (complexAffineOrdinary c b L.symm v) ↔
      OrdinaryConstraint b (affineOldConstraint L M) v := by
  unfold OrdinaryConstraint
  simp only [affine_constraint_sum]

private theorem affine_target_constraint {p : ℕ} (M : Fin p → Fin n → ℝ) (t : Space n)
    (h : OrdinaryConstraint c M (fun j => (t j : ℂ))) :
    OrdinaryConstraint b (affineOldConstraint L M)
      (fun j => (affineOrdinaryMap b c L t j : ℂ)) := by
  rw [← complexAffineOrdinary_real, ← affine_constraint_iff, complexAffineOrdinary_left_inv]
  exact h

private theorem affineOrdinaryTest_deriv_bound {N : ℕ} (T : OrdinaryTest n b N)
    (z : ℂ) (hz : z ∈ T.domain) :
    ‖deriv (affineOrdinaryTest b c L T).value z‖ ≤
      ‖complexOrdinaryLinear L.symm.toContinuousLinearMap‖ * ‖deriv T.value z‖ := by
  let M : ComplexSpace n →L[ℂ] ComplexSpace n :=
    complexOrdinaryLinear L.symm.toContinuousLinearMap
  have houter : HasFDerivAt (complexAffineOrdinary c b L.symm) M (T.value z) := by
    simpa [complexAffineOrdinary, M] using
      (M.hasFDerivAt (x := T.value z)).const_add (fun i => ((c - L.symm b) i : ℂ))
  have hcomp := houter.comp_hasDerivAt z (T.holomorphic z hz).differentiableAt.hasDerivAt
  have hderiv : deriv (fun w => complexAffineOrdinary c b L.symm (T.value w)) z =
      M (deriv T.value z) := hcomp.deriv
  change ‖deriv (fun w => complexAffineOrdinary c b L.symm (T.value w)) z‖ ≤ _
  rw [hderiv]
  exact M.le_opNorm _

private theorem samePacketPath_heq {b' : Space n} {R S : PacketRequest m n k b'}
    {T T' : PacketTest F n b' R} {U U' : PacketTest F n b' S}
    (hT : HEq T T') (h : SamePacketPath T U) (hU : HEq U U') :
    SamePacketPath T' U' := by
  cases eq_of_heq hT
  cases eq_of_heq hU
  exact h

@[simp] private theorem affineCore_tree_children (P : AffineDatumSource Tag F n b)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    (affineCore b c L P.core).tree.children sign j α = P.core.tree.children sign j α := rfl

@[simp] private theorem affineCore_background_children (P : AffineDatumSource Tag F n b)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) :
    ((affineCore b c L P.core).backgroundAtlas l).tree.children sign j α =
      (P.core.backgroundAtlas l).tree.children sign j α := rfl

private theorem affine_successor_roomFits (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b} {R₁ : PacketRequest m n k c}
    (hOrd : R₁.ordinary = (pullRequest b c L R).ordinary)
    (hFit : OrdinaryRoomFits (affineCore b c L P.core) (pullRequest b c L R) R₁) :
    OrdinaryRoomFits P.core R
      (requestWithRoom (joinRequest b c L R R₁) R.ordinary) := by
  refine ⟨?_, affine_join_requirements_fit b c L hFit.2.1, affine_join_items_fit b c L hFit.2.2⟩
  intro sign α hterminal hNew
  have hNew' : PacketRequest.NewLabel (affineCore b c L P.core)
      (pullRequest b c L R) R₁ sign α := by
    simpa only [PacketRequest.NewLabel, requestWithRoom, joinRequest, pushRequest, pullRequest,
      affineCore_tree_children, affineCore_background_children] using hNew
  intro x hx
  let y := complexAffineOrdinary c b L.symm x
  have hy : y ∈ closure R₁.ordinary.larger := by
    rw [hOrd]
    change y ∈ closure (affineRoom b c L R.ordinary).larger
    change y ∈ closure
      ((complexAffineHomeomorph b c L) ⁻¹' R.ordinary.larger)
    rw [← (complexAffineHomeomorph b c L).preimage_closure]
    change complexAffineOrdinary b c L y ∈ closure R.ordinary.larger
    rw [complexAffineOrdinary_right_inv]
    exact hx
  have hy' : y ∈ closure (pullRequest b c L R).ordinary.larger := by
    simpa [hOrd] using hy
  have hdom := hFit.1 sign α hterminal hNew' hy'
  change complexAffineOrdinary b c L y ∈
    (P.core.coefficient sign (α.terminalExponent hterminal)).domain at hdom
  rw [complexAffineOrdinary_right_inv] at hdom
  exact hdom

private theorem affine_successor_later {R' : PacketRequest m n k b}
    {R₁ : PacketRequest m n k c}
    (hLater : LaterRequestExtension (pullRequest b c L R') R₁) :
    LaterRequestExtension R'
      (requestWithRoom (joinRequest b c L R' R₁) R'.ordinary) := by
  rcases laterExtension_joinRequest b c L hLater with
    ⟨href, heps, hbuf, hsafe, hcollar, hnorm, kept⟩
  refine ⟨refines_requestWithRoom href R'.ordinary R'.ordinary subset_rfl subset_rfl,
    heps, hbuf, hsafe, hcollar, ?_, kept⟩
  intro r hr hnot j hj l hl
  exact hnorm r hr hnot j hj l hl

private theorem affine_request_refines_pullJoin {R : PacketRequest m n k b}
    {R₁ : PacketRequest m n k c}
    (hOrd : R₁.ordinary = (pullRequest b c L R).ordinary) :
    R₁.Refines
      (pullRequest b c L (requestWithRoom (joinRequest b c L R R₁) R.ordinary)) := by
  rcases refines_pull_joinRequest b c L R R₁ with
    ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, -, -, hreq⟩
  refine ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, ?_, ?_, hreq⟩
  · change (pullRequest b c L R).ordinary.smaller ⊆ R₁.ordinary.smaller
    rw [← hOrd]
  · change (pullRequest b c L R).ordinary.larger ⊆ R₁.ordinary.larger
    rw [← hOrd]

/-- The growth constant of a new request. -/
def affineGrowthBound (P : AffineDatumSource Tag F n b) (Lr : PacketRequest m n k c) : ℝ :=
  pulledGrowth c L Lr (P.data.uniform_forward_anchors.growthBound (pushRequest b c L Lr))

private theorem pushPull_growthExtension {R : PacketRequest m n k b} :
    (pushRequest b c L (pullRequest b c L R)).GrowthExtension R := by
  have h : (pushRequest b c L (pullRequest b c L R)).Refines R :=
    push_pull_refines (b := b) (c := c) (L := L) R
  refine ⟨h, rfl, h.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem pullSelectedFamily_labelGrowth (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily P.data.availability
      P.data.uniform_forward_anchors.rateConstant R)
    (hS : P.data.uniform_forward_anchors.certified R S) :
    (pullSelectedFamily b c L P S).LabelGrowth (affineGrowthBound b c L P) := by
  intro Lr hLr
  have h0 := pushRequest_growthExtension b c L hLr
  have hExt := PacketRequest.GrowthExtension.trans h0 (pushPull_growthExtension b c L)
  exact pullLabelGrowth b c L
    (P.data.uniform_forward_anchors.certified_growth R S hS (pushRequest b c L Lr) hExt)

private theorem pullSelectedFamily_certified (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily P.data.availability
      P.data.uniform_forward_anchors.rateConstant R)
    (hS : P.data.uniform_forward_anchors.certified R S) :
    P.data.uniform_forward_anchors.TransportCertificate
      (V' := pullDatumAvailability b c L P P.data.availability) id
      P.data.uniform_forward_anchors.rateConstant (affineGrowthBound b c L P)
      (pullRequest b c L R) (pullSelectedFamily b c L P S) := by
  refine ⟨⟨R, S, ?_, hS⟩, pullSelectedFamily_labelGrowth b c L P S hS⟩
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro q
    rfl
  · intro e he
    exact ⟨e, by simpa [pullSelectedFamily, pullControlled] using he, rfl⟩
  · intro e he
    exact ⟨e, by simpa [pullSelectedFamily, pullControlled] using he, rfl⟩

/-- The complex affine ordinary change is affine: differences of its values are its linear part
applied to the difference of the arguments. -/
private theorem complexAffineOrdinary_sub_linear (v w : ComplexSpace n) :
    complexAffineOrdinary b c L v - complexAffineOrdinary b c L w =
      complexOrdinaryLinear L.toContinuousLinearMap (v - w) := by
  unfold complexAffineOrdinary
  rw [map_sub]
  abel

/-- The real affine change from the new point back to the old point, followed by the change
the other way, is the identity. -/
private theorem affineOrdinaryMap_symm_comp (t : Space n) :
    affineOrdinaryMap c b L.symm (affineOrdinaryMap b c L t) = t := by
  simp only [affineOrdinaryMap, map_add, map_sub, ContinuousLinearEquiv.symm_apply_apply]
  abel

/-- The affine change carries the profile `b + s (x - b)` to the profile `c + s (F x - c)`, where
`F` is the complex affine change. -/
private theorem complexAffineOrdinary_profile (x : Space n) (s : ℂ) (j : Fin n) :
    complexAffineOrdinary c b L.symm (fun i => (b i : ℂ) + s * ((x i : ℂ) - (b i : ℂ))) j =
      (c j : ℂ) + s * (complexAffineOrdinary c b L.symm (fun i => (x i : ℂ)) j - (c j : ℂ)) := by
  have hbase : complexAffineOrdinary c b L.symm (fun i => (b i : ℂ)) = fun i => (c i : ℂ) :=
    complexAffineOrdinary_base c b L.symm
  have h1 := complexAffineOrdinary_sub_linear c b L.symm
    (fun i => (b i : ℂ) + s * ((x i : ℂ) - (b i : ℂ))) (fun i => (b i : ℂ))
  have h2 := complexAffineOrdinary_sub_linear c b L.symm (fun i => (x i : ℂ))
    (fun i => (b i : ℂ))
  rw [hbase] at h1 h2
  have hv : (fun i => (b i : ℂ) + s * ((x i : ℂ) - (b i : ℂ))) - (fun i => (b i : ℂ)) =
      s • ((fun i => (x i : ℂ)) - (fun i => (b i : ℂ))) := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have key : complexAffineOrdinary c b L.symm (fun i => (b i : ℂ) + s * ((x i : ℂ) - (b i : ℂ)))
      - (fun i => (c i : ℂ)) =
      s • (complexAffineOrdinary c b L.symm (fun i => (x i : ℂ)) - (fun i => (c i : ℂ))) := by
    rw [h1, h2, hv, map_smul]
  have hj := congrFun key j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj
  linear_combination hj

/-- Carrying a selected family to the transported core carries its value-offset profile, with
the ordinary parts moved by the fixed affine change. -/
private theorem pullSelectedFamily_valueOffsetProfile (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily P.data.availability P.data.uniform_forward_anchors.rateConstant R)
    {x x' : ℕ → Space n} {center : ℕ → ℝ} (hx : ∀ q, affineOrdinaryMap c b L.symm (x q) = x' q)
    (h : S.ValueOffsetProfile x center) :
    (pullSelectedFamily b c L P S).ValueOffsetProfile x' center := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨φ, h1, h2, h3, h4, ?_, h6⟩
  intro q z i
  have hS : (S.family.test q).ordinary.value z =
      fun j => (b j : ℂ) + (φ q).value z 0 * ((x q j : ℂ) - (b j : ℂ)) :=
    funext fun j => h5 q z j
  change complexAffineOrdinary c b L.symm ((S.family.test q).ordinary.value z) i = _
  rw [hS, complexAffineOrdinary_profile b c L (x q) ((φ q).value z 0) i, ← hx q,
    complexAffineOrdinary_real]

/-- Carrying a selected family to the transported core carries its slow value-offset profile, with
the ordinary parts moved by the fixed affine change (the scalar tests and the working anchors are
kept). -/
private theorem pullSelectedFamily_slowValueOffsetProfile (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily P.data.availability P.data.uniform_forward_anchors.rateConstant R)
    {x x' : ℕ → Space n} {center : ℕ → ℝ} (hx : ∀ q, affineOrdinaryMap c b L.symm (x q) = x' q)
    (h : S.SlowValueOffsetProfile x center) :
    (pullSelectedFamily b c L P S).SlowValueOffsetProfile x' center := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨φ, h1, h2, h3, h4, ?_, h6, h7⟩
  intro q z i
  have hS : (S.family.test q).ordinary.value z =
      fun j => (b j : ℂ) + (φ q).value z 0 * ((x q j : ℂ) - (b j : ℂ)) :=
    funext fun j => h5 q z j
  change complexAffineOrdinary c b L.symm ((S.family.test q).ordinary.value z) i = _
  rw [hS, complexAffineOrdinary_profile b c L (x q) ((φ q).value z 0) i, ← hx q,
    complexAffineOrdinary_real]

/-- Carrying a selected family to the transported core carries its growth at a request, once the
growth of the source family applies to every pushed extension of the transported request. -/
private theorem pullSelectedFamily_growthAt (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily P.data.availability P.data.uniform_forward_anchors.rateConstant R)
    {Rb : PacketRequest m n k b} (hS : S.GrowthAt Rb P.data.uniform_forward_anchors.growthBound)
    {Rc : PacketRequest m n k c}
    (hpush : ∀ L' : PacketRequest m n k c, L'.GrowthExtension Rc →
      (pushRequest b c L L').GrowthExtension Rb) :
    (pullSelectedFamily b c L P S).GrowthAt Rc (affineGrowthBound b c L P) := by
  intro L' hL'
  obtain ⟨h1, h2⟩ := hS (pushRequest b c L L') (hpush L' hL')
  exact ⟨pullLabelGrowth b c L h1, fun q => pullLabelGrowth b c L (h2 q)⟩

/-- The growth extensions of a transported request push to growth extensions of the request
that the base successor call receives. -/
private theorem affine_pushRequest_growth_joinRequest (R₀ : PacketRequest m n k b)
    {R₁ L' : PacketRequest m n k c} (hL : L'.GrowthExtension R₁)
    (hOrd : R₁.ordinary = (pullRequest b c L R₀).ordinary) :
    (pushRequest b c L L').GrowthExtension
      (requestWithRoom (joinRequest b c L R₀ R₁) R₀.ordinary) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩ := hL.refines
  have hsmall : R₀.ordinary.smaller ⊆ (pushRequest b c L L').ordinary.smaller := by
    intro x hx
    have hx' : complexAffineOrdinary c b L.symm x ∈ R₁.ordinary.smaller := by
      rw [hOrd]
      change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm x) ∈
        R₀.ordinary.smaller
      rw [complexAffineOrdinary_right_inv]
      exact hx
    exact hs hx'
  have hlarge : R₀.ordinary.larger ⊆ (pushRequest b c L L').ordinary.larger := by
    intro x hx
    have hx' : complexAffineOrdinary c b L.symm x ∈ R₁.ordinary.larger := by
      rw [hOrd]
      change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm x) ∈
        R₀.ordinary.larger
      rw [complexAffineOrdinary_right_inv]
      exact hx
    exact hl hx'
  have hder : (pushRequest b c L L').derivatives ⊆
      (requestWithRoom (joinRequest b c L R₀ R₁) R₀.ordinary).derivatives := by
    intro w hw
    exact Finset.mem_union_right _ (pushWords_mono L hL.derivatives hw)
  refine ⟨⟨h1, hL.retainedJoins.symm.subset, hder, h4, h5, h6, h7, h8, h9, h10, h11, hsmall,
    hlarge, requirements_map_preimage_mono _ hreq⟩, hL.retainedJoins, hder, hL.maximumJoinEpsilon, hL.normalizations, hL.jetOrder,
    hL.taylorOrder, hL.backstep, hL.angularBufferPowers, hL.safeIntervalLength,
    hL.collarWindowConstant⟩

/-- A base room fit of the transported source request gives a room fit of the transported
requests: the labels are the same and the coefficient domains are preimages under the affine
change. -/
private theorem affine_pull_roomFits (P : AffineDatumSource Tag F n b)
    {R R' : PacketRequest m n k b} (h : OrdinaryRoomFits P.core R R') :
    OrdinaryRoomFits (affineCore b c L P.core) (pullRequest b c L R) (pullRequest b c L R') := by
  refine ⟨?_, affine_pull_requirements_fit b c L h.2.1, affine_pull_items_fit b c L h.2.2⟩
  intro sign α hterminal hNew
  have hNew' : PacketRequest.NewLabel P.core R R' sign α := by
    simpa only [PacketRequest.NewLabel, pullRequest, requestWithRoom,
      affineCore_tree_children, affineCore_background_children] using hNew
  intro x hx
  have hx' : complexAffineOrdinary b c L x ∈ closure R.ordinary.larger := by
    have h1 : x ∈ closure ((complexAffineHomeomorph b c L) ⁻¹' R.ordinary.larger) := hx
    rw [← (complexAffineHomeomorph b c L).preimage_closure] at h1
    exact h1
  exact (h.1 sign α hterminal hNew') hx'

/-- The family clauses carried to the affinely transported core.
Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374. -/
theorem pull_forwardFamilies (P : AffineDatumSource Tag F n b) :
    ForwardFamilyClauses (pullDatumAvailability b c L P P.data.availability)
      P.data.uniform_forward_anchors.rateConstant (affineGrowthBound b c L P)
      (P.data.uniform_forward_anchors.TransportCertificate
        (V' := pullDatumAvailability b c L P P.data.availability) id
        P.data.uniform_forward_anchors.rateConstant (affineGrowthBound b c L P)) := by
  refine ⟨?_, ?_, ?_, pull_rebase b c L P⟩
  · intro R S hcert R₁ hLater held hOrd hFit background
    rcases hcert with ⟨⟨R₀, S₀, hImage, hCertified⟩, hGrowth⟩
    have hhist : ∀ q, S.history q = S₀.history q := fun q => by
      simpa [pullDatumAvailability] using hImage.1 q
    have hReq : pullRequest b c L R₀ = R := by
      calc
        pullRequest b c L R₀ =
            pullRequest b c L ((P.data.availability.state (S₀.history 0)).request) := by
          rw [S₀.request 0]
        _ = ((pullDatumAvailability b c L P P.data.availability).state (S.history 0)).request := by
          rw [hhist 0]
          rfl
        _ = R := S.request 0
    subst R
    let RbaseNext := requestWithRoom (joinRequest b c L R₀ R₁) R₀.ordinary
    have hLaterBase : LaterRequestExtension R₀ RbaseNext :=
      affine_successor_later b c L hLater
    have hFitBase : OrdinaryRoomFits P.core R₀ RbaseNext :=
      affine_successor_roomFits b c L P hOrd hFit
    have hHeldBase : HeldDemandsKept R₀ RbaseNext :=
      let kept := joinRequest_heldDemandsKept b c L held
      ⟨kept.words, ⟨kept.items.labels, kept.items.uses, kept.items.normalizations,
        kept.items.transitions, kept.items.earlierTransitions⟩, kept.entries⟩
    have hBackgroundBase : BackgroundRoomFits P.core R₀ RbaseNext := by
      refine affine_original_backgroundRoomFits b c L P.core (S := pullRequest b c L R₀) rfl rfl rfl rfl
        (fun x hx => ?_) background
      change complexAffineOrdinary c b L.symm x ∈
        closure ((complexAffineHomeomorph b c L) ⁻¹' R₀.ordinary.larger)
      rw [← (complexAffineHomeomorph b c L).preimage_closure]
      change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm x) ∈ closure R₀.ordinary.larger
      rw [complexAffineOrdinary_right_inv]
      exact hx
    obtain ⟨R₂, hRef₂, hLater₂, hFit₂, hJoins₂, hCollar₂, minShift, hmin, hback₂, hFamilies₂⟩ :=
      P.data.uniform_forward_anchors.forward_families.successors R₀ S₀ hCertified RbaseNext
        hLaterBase hHeldBase rfl hFitBase hBackgroundBase
    have hRef₁ : R₁.Refines (pullRequest b c L RbaseNext) :=
      affine_request_refines_pullJoin b c L hOrd
    have hRefOut : R₁.Refines (pullRequest b c L R₂) :=
      refines_trans hRef₁ (pullRequest_refines hRef₂)
    have hLaterOut : LaterRequestExtension (pullRequest b c L R₀) (pullRequest b c L R₂) :=
      laterExtension_pull b c L hLater₂
    refine ⟨pullRequest b c L R₂, hRefOut, hLaterOut, affine_pull_roomFits b c L P hFit₂, ?_, ?_,
      minShift, hmin, hback₂, ?_⟩
    · simpa [RbaseNext, requestWithRoom, joinRequest, pushRequest, pullRequest] using hJoins₂
    · simpa [RbaseNext, requestWithRoom, joinRequest, pushRequest, pullRequest] using hCollar₂
    · intro shift hshift
      obtain ⟨S₂, hExact₂, hFloor₂, hSucc₂, hExpr₂, hClock₂, hPhase₂, hCertified₂, hGrowth₂⟩ :=
        hFamilies₂ shift hshift
      let S₂' := pullSelectedFamily b c L P S₂
      refine ⟨S₂', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q
        obtain ⟨bounds₂, hb₂⟩ := hExact₂ q
        refine ⟨pullBounds b c L bounds₂, ?_⟩
        change pullState b c L (P.data.availability.state (S₂.history q)) = _
        rw [hb₂]
        rfl
      · simpa [S₂', SelectedHistoryFamily.StartFloor, pullSelectedFamily, pullControlled,
          pullPacketTest, pullRequest, requestWithRoom] using hFloor₂
      · intro q
        have hOrig := hSucc₂ q
        have hTest := pullSelectedFamily_test_heq b c L P S₀ S hhist q
        have hTestEq : pullPacketTest b c L (S₀.family.test q) = S.family.test q :=
          eq_of_heq hTest
        have hPath := samePacketPath_pull b c L hOrig.1
        have hWork := packetTest_workingAnchor_heq hTest.symm
        have hLift := pullSelectedFamily_lift_eq b c L P S₀ S hhist q
        refine ⟨samePacketPath_heq hTest hPath HEq.rfl, ?_, ?_, ?_⟩
        · calc
            (S₂'.family.test q).workingAnchor = (S₂.family.test q).workingAnchor := rfl
            _ = (S₀.family.test q).workingAnchor + shift := hOrig.2.1
            _ = (pullPacketTest b c L (S₀.family.test q)).workingAnchor + shift := by rfl
            _ = (S.family.test q).workingAnchor + shift := by rw [hWork.symm]
        · calc
            (S₂'.evaluation q).lift = (S₂.evaluation q).lift := rfl
            _ = (S₀.evaluation q).lift := hOrig.2.2.1
            _ = (S.evaluation q).lift := hLift.symm
        · intro sign j hj
          have hj₀ : j ∈ R₀.retainedJoins := by
            simpa [pullRequest, requestWithRoom] using hj
          rcases hOrig.2.2.2 sign j hj₀ with ⟨heps, hgood, hcollar⟩
          refine ⟨?_, ?_, ?_⟩
          · change (pullPacketTest b c L (S₂.family.test q)).geometry.epsilon j = _
            rw [← hTestEq]
            simpa [pullPacketTest] using heps
          · change ∀ u,
              ((pullPacketTest b c L (S₂.family.test q)).geometry.room sign j).start < u →
              ((S.family.test q).geometry.room sign j).start < u →
              ((pullPacketTest b c L (S₂.family.test q)).geometry.room sign j).good u =
                ((S.family.test q).geometry.room sign j).good u
            rw [← hTestEq]
            simpa [pullPacketTest] using hgood
          · change ∀ z ∈ ((pullPacketTest b c L (S₂.family.test q)).geometry.room sign j).collar,
              ((S.family.test q).geometry.room sign j).start < z.re →
              z ∈ ((S.family.test q).geometry.room sign j).collar
            rw [← hTestEq]
            simpa [pullPacketTest] using hcollar
      · intro e he
        obtain ⟨e₀, he₀, heEq₀⟩ := hImage.2.2 e he
        obtain ⟨e₂, he₂, heEq₂⟩ := hExpr₂ e₀ he₀
        exact ⟨e₂, by simpa [S₂', pullSelectedFamily, pullControlled] using he₂,
          heEq₀.trans heEq₂⟩
      · obtain ⟨e, he, heEq⟩ := hClock₂
        exact ⟨e, by simpa [S₂', pullSelectedFamily, pullControlled] using he, heEq⟩
      · simpa [S₂', UniformHorizontalPhase, pullSelectedFamily, pullControlled, pullPacketTest]
          using hPhase₂
      · refine ⟨⟨R₂, S₂, ?_, hCertified₂⟩,
          pullSelectedFamily_labelGrowth b c L P S₂ hCertified₂⟩
        refine ⟨?_, ⟨?_, ?_⟩⟩
        · intro q
          rfl
        · intro e he
          exact ⟨e, by simpa [S₂', pullSelectedFamily, pullControlled] using he, rfl⟩
        · intro e he
          exact ⟨e, by simpa [S₂', pullSelectedFamily, pullControlled] using he, rfl⟩
      · exact pullSelectedFamily_growthAt b c L P S₂ hGrowth₂ fun L' hL' =>
          affine_pushRequest_growth_joinRequest b c L R₀ hL' hOrd
  · intro K hK hKn
    let H := complexAffineHomeomorph b c L
    let K₀ := H '' K
    have hK₀ : IsCompact K₀ := hK.image H.continuous_toFun
    have hK₀n : K₀ ∈ 𝓝 (fun j => (b j : ℂ)) := by
      have hbase : H (fun j => (c j : ℂ)) = fun j => (b j : ℂ) := by
        change complexAffineOrdinary b c L _ = _
        exact complexAffineOrdinary_base b c L
      rw [← hbase, ← H.map_nhds_eq (fun j => (c j : ℂ)), Filter.mem_map]
      exact mem_of_superset hKn (by
        intro z hz
        exact ⟨z, hz, rfl⟩)
    have hprobes := P.data.uniform_forward_anchors.forward_families.probes K₀ hK₀ hK₀n
    intro A p M R₀ hR₀
    have hR₀' : (pushRequest b c L R₀).retainedJoins = ∅ := hR₀
    obtain ⟨room₀, hroom₀, hb₀, hprobe₀⟩ :=
      hprobes (pullRegimeBack b c L P A) p (affineOldConstraint L M) (pushRequest b c L R₀) hR₀'
    let room := affineOrdinaryMap b c L ⁻¹' room₀
    refine ⟨room, hroom₀.preimage (affineOrdinaryMap_continuous b c L), ?_, ?_⟩
    · change affineOrdinaryMap b c L c ∈ room₀
      rw [affineOrdinaryMap_base]
      exact hb₀
    · intro t ht hconstraint
      let t₀ := affineOrdinaryMap b c L t
      have ht₀ : t₀ ∈ room₀ := ht
      have hconstraint₀ : OrdinaryConstraint b (affineOldConstraint L M)
          (fun j => (t₀ j : ℂ)) := affine_target_constraint b c L M t hconstraint
      obtain ⟨Rs1, Rs, S₀, T₀, lead, hGext, hRefB, hjoins, hroomK, hsmaller, hlead, hleadInf,
        hanchors, htargetOrdinary, hinput, hlift, happrox, hsubspace, hcert, hGrowthB, hVOPB,
        hindex⟩ := hprobe₀ t₀ ht₀ hconstraint₀
      let S' := pullSelectedFamily b c L P S₀
      let T' := pushTargets b c L T₀
      have hRefOut : R₀.Refines (pullRequest b c L Rs) :=
        refines_trans (refines_pull_push (b := b) (c := c) (L := L) R₀)
          (pullRequest_refines (refines_trans hGext.refines hRefB))
      refine ⟨R₀, pullRequest b c L Rs, S', T', lead, PacketRequest.GrowthExtension.refl R₀,
        hRefOut, ?_, ?_, ?_, hlead, hleadInf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [pullRequest, requestWithRoom] using hjoins
      · intro z hz
        have hz₀ : H z ∈ Rs.ordinary.larger := by
          change H z ∈ Rs.ordinary.larger at hz
          exact hz
        obtain ⟨w, hw, hEq⟩ := hroomK hz₀
        have hEq' : H w = H z := hEq
        have hwz : w = z := H.injective hEq'
        simpa [hwz] using hw
      · change complexAffineOrdinary b c L (fun j => (t j : ℂ)) ∈ Rs.ordinary.smaller
        rw [complexAffineOrdinary_real]
        simpa [t₀] using hsmaller
      · intro q
        simpa [S', pullSelectedFamily, pullControlled, pullPacketTest] using hanchors q
      · intro q j
        change affinePacketInput k c b L.symm (T₀.point q) (Fin.castAdd k j) = t j
        rw [affinePacketInput_ordinary]
        have hpoint : (fun i => T₀.point q (Fin.castAdd k i)) = t₀ := by
          funext i
          exact htargetOrdinary q i
        rw [hpoint]
        have hInv : affineOrdinaryMap c b L.symm t₀ = t := by
          simpa [t₀] using
            affineOrdinaryMap_inverse_real (b := c) (c := b) (L := L.symm) t
        exact congrFun hInv j
      · intro q
        have hnewInput :
            complexAffinePacketInput k b c L ((S'.family.test q).input
              (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ)) =
              fun j => (T₀.point q j : ℂ) := by
          simpa [S', pullSelectedFamily, pullControlled, pullPacketTest] using
            pullPacketTest_input b c L (S₀.family.test q)
              (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ) |>.trans (hinput q)
        have htargetInput :
            complexAffinePacketInput k b c L (fun j => (T'.point q j : ℂ)) =
              fun j => (T₀.point q j : ℂ) := by
          rw [complexAffinePacketInput_real b c L (T'.point q)]
          change (fun j =>
            (affinePacketInput k b c L (affinePacketInput k c b L.symm (T₀.point q)) j : ℂ)) = _
          rw [affinePacketInput_right_inv]
        apply complexAffinePacketInput_injective b c L
        exact hnewInput.trans htargetInput.symm
      · intro q
        change (S₀.evaluation q).lift true P.core.firstBand = T₀.lift q
        exact hlift q
      · intro r ε hr hε
        let κ : ℝ := ‖complexOrdinaryLinear L.symm.toContinuousLinearMap‖
        have hκ : 0 ≤ κ := norm_nonneg _
        have hε' : 0 < ε / (κ + 1) := div_pos hε (by positivity)
        have hnear := happrox r (ε / (κ + 1)) hr hε'
        have htarget :
            complexAffineOrdinary c b L.symm (fun j => (t₀ j : ℂ)) =
              fun j => (t j : ℂ) := by
          rw [complexAffineOrdinary_real]
          have hInv : affineOrdinaryMap c b L.symm t₀ = t := by
            simpa [t₀] using
              affineOrdinaryMap_inverse_real (b := c) (c := b) (L := L.symm) t
          exact congrArg (fun x : Space n => fun j => (x j : ℂ)) hInv
        filter_upwards [hnear] with q hq
        intro z hz₁ hz₂
        have hdist := complexAffineOrdinary_dist c b L.symm
          ((S₀.family.test q).ordinary.value z) (fun j => (t₀ j : ℂ))
        have hdist' :
            dist (complexAffineOrdinary c b L.symm ((S₀.family.test q).ordinary.value z))
              (fun j => (t j : ℂ)) ≤ κ * dist ((S₀.family.test q).ordinary.value z)
              (fun j => (t₀ j : ℂ)) := by
          rw [← htarget]
          simpa [κ] using hdist
        have hfrac : κ * (ε / (κ + 1)) < ε := by
          have hκfrac : κ / (κ + 1) < 1 :=
            (div_lt_one (by positivity)).2 (by linarith)
          calc
            κ * (ε / (κ + 1)) = ε * (κ / (κ + 1)) := by ring
            _ < ε * 1 := mul_lt_mul_of_pos_left hκfrac hε
            _ = ε := by ring
        change ‖complexAffineOrdinary c b L.symm ((S₀.family.test q).ordinary.value z) -
            (fun j => (t j : ℂ))‖ < ε
        calc
          ‖complexAffineOrdinary c b L.symm ((S₀.family.test q).ordinary.value z) -
              (fun j => (t j : ℂ))‖ =
            dist (complexAffineOrdinary c b L.symm ((S₀.family.test q).ordinary.value z))
              (fun j => (t j : ℂ)) := by rw [dist_eq_norm]
          _ ≤ κ * dist ((S₀.family.test q).ordinary.value z) (fun j => (t₀ j : ℂ)) := hdist'
          _ = κ * ‖(S₀.family.test q).ordinary.value z - (fun j => (t₀ j : ℂ))‖ := by
            rw [dist_eq_norm]
          _ ≤ κ * (ε / (κ + 1)) := mul_le_mul_of_nonneg_left (hq z hz₁ hz₂).le hκ
          _ < ε := hfrac
      · intro q z
        change OrdinaryConstraint c M
          (complexAffineOrdinary c b L.symm ((S₀.family.test q).ordinary.value z))
        exact (affine_constraint_iff b c L M _).mpr (hsubspace q z)
      · exact pullSelectedFamily_certified b c L P S₀ hcert
      · exact pullSelectedFamily_growthAt b c L P S₀ hGrowthB fun L' hL' =>
          PacketRequest.GrowthExtension.trans (pushRequest_growthExtension b c L hL') hGext
      · exact pullSelectedFamily_valueOffsetProfile b c L P S₀
          (x := fun _ => t₀) (x' := fun _ => t) (fun q => affineOrdinaryMap_symm_comp b c L t)
          hVOPB
      · rcases hindex with ⟨index, hindexMono, hfree⟩
        refine ⟨index, hindexMono, ?_⟩
        intro q
        simpa [T', pushTargets, pullRegimeBack, affinePacketInput_free] using hfree q
  · intro p M R T hT
    let Rold := pushRequest b c L R
    let Wold := (P.data.plan Rold).working
    have hSmall : ∀ t : Space n,
        (fun j => (t j : ℂ)) ∈ (pullRequest b c L Wold).ordinary.smaller →
          (fun j => (affineOrdinaryMap b c L t j : ℂ)) ∈ Wold.ordinary.smaller := by
      intro t ht
      exact pull_smaller_affine b c L t ht
    let Told := affineTargets c L P hSmall T
    have hTargetConstraint : ∀ q,
        OrdinaryConstraint b (affineOldConstraint L M)
          (fun j => (Told.point q (Fin.castAdd k j) : ℂ)) := by
      intro q
      have h := affine_target_constraint b c L M
        (fun j => T.point q (Fin.castAdd k j)) (hT q)
      have hpoint : (fun j => (Told.point q (Fin.castAdd k j) : ℂ)) =
          fun j => (affineOrdinaryMap b c L
            (fun i => T.point q (Fin.castAdd k i)) j : ℂ) := by
        dsimp [Told, affineTargets]
        funext j
        rw [affinePacketInput_ordinary]
      rw [hpoint]
      exact h
    obtain ⟨σ, lead, S₀, hσ, hlead, hleadInf, hanchors, hinput, hlift, hslow,
      hsubspace, hcert, hGrowthA, hVOPA⟩ :=
      P.data.uniform_forward_anchors.forward_families.aimed p (affineOldConstraint L M)
        Rold Told hTargetConstraint
    let S' := pullSelectedFamily b c L P S₀
    have hxA : ∀ q, affineOrdinaryMap c b L.symm (fun i => Told.point (σ q) (Fin.castAdd k i)) =
        fun i => T.point (σ q) (Fin.castAdd k i) := by
      intro q
      have hpoint : (fun i => Told.point (σ q) (Fin.castAdd k i)) =
          affineOrdinaryMap b c L (fun i => T.point (σ q) (Fin.castAdd k i)) := by
        dsimp [Told, affineTargets]
        funext j
        rw [affinePacketInput_ordinary]
      rw [hpoint]
      exact affineOrdinaryMap_symm_comp b c L _
    refine ⟨σ, lead, S', hσ, hlead, hleadInf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      simpa [S', pullSelectedFamily, pullControlled, pullPacketTest] using hanchors q
    · intro q
      have hnewInput :
          complexAffinePacketInput k b c L ((S'.family.test q).input
            (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ)) =
            fun j => (Told.point (σ q) j : ℂ) := by
        simpa [S', pullSelectedFamily, pullControlled, pullPacketTest] using
          pullPacketTest_input b c L (S₀.family.test q)
              (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ) |>.trans (hinput q)
      have htargetInput :
          complexAffinePacketInput k b c L (fun j => (T.point (σ q) j : ℂ)) =
            fun j => (Told.point (σ q) j : ℂ) := by
        rw [complexAffinePacketInput_real b c L (T.point (σ q))]
        simp [Told, affineTargets]
      apply complexAffinePacketInput_injective b c L
      exact hnewInput.trans htargetInput.symm
    · intro q
      change (S₀.evaluation q).lift true P.core.firstBand = T.lift (σ q)
      simpa [Told, affineTargets] using hlift q
    · intro backstep hback
      obtain ⟨width, slope, hwidth, hslope, hslow₀⟩ := hslow backstep hback
      let κ : ℝ := ‖complexOrdinaryLinear L.symm.toContinuousLinearMap‖
      have hκ : 0 ≤ κ := norm_nonneg _
      refine ⟨width, fun q => κ * slope q, hwidth, ?_, ?_⟩
      · simpa [κ] using hslope.const_mul κ
      · intro q z hz₁ hz₂
        have hz₁₀ : (S₀.family.test q).workingAnchor - backstep ≤ z.re := by
          simpa [S', pullSelectedFamily, pullControlled, pullPacketTest] using hz₁
        have hbase := hslow₀ q z hz₁₀ hz₂
        refine ⟨?_, ?_⟩
        · change z ∈ (S₀.family.test q).ordinary.domain
          exact hbase.1
        · have hderiv := affineOrdinaryTest_deriv_bound b c L
            (S₀.family.test q).ordinary z hbase.1
          calc
            ‖deriv (S'.family.test q).ordinary.value z‖ ≤
                κ * ‖deriv (S₀.family.test q).ordinary.value z‖ := by
              change ‖deriv (affineOrdinaryTest b c L (S₀.family.test q).ordinary).value z‖ ≤ _
              simpa [κ] using hderiv
            _ ≤ κ * slope q := mul_le_mul_of_nonneg_left hbase.2 hκ
    · intro q z
      change OrdinaryConstraint c M (complexAffineOrdinary c b L.symm
        ((S₀.family.test q).ordinary.value z))
      exact (affine_constraint_iff b c L M _).mpr (hsubspace q z)
    · exact pullSelectedFamily_certified b c L P S₀ hcert
    · exact pullSelectedFamily_growthAt b c L P S₀ hGrowthA fun L' hL' =>
        pushRequest_growthExtension b c L hL'
    · exact pullSelectedFamily_slowValueOffsetProfile b c L P S₀
        (x := fun q i => Told.point (σ q) (Fin.castAdd k i))
        (x' := fun q i => T.point (σ q) (Fin.castAdd k i)) hxA hVOPA


end Hilbert16.OrdinaryPacketPackages
