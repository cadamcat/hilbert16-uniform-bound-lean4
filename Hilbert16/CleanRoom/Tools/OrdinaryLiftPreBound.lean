import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryInverseValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Tools.BoundedOrdinaryCoefficients
import Hilbert16.CleanRoom.Tools.OrdinaryBoundPullback
import Hilbert16.CleanRoom.Tools.OrdinaryCalibratedLift
import Hilbert16.CleanRoom.Tools.OrdinaryCoefficientRead
import Hilbert16.CleanRoom.Tools.OrdinaryCurrentWidth
import Hilbert16.CleanRoom.Tools.OrdinaryOpeningSize
import Hilbert16.CleanRoom.Tools.OrdinaryPhysicalProjection
import Hilbert16.CleanRoom.Tools.OrdinaryReplayReceipt
import Hilbert16.CleanRoom.Tools.PhysicalOrdinaryFree
import Hilbert16.CleanRoom.Tools.PhysicalTracks
import Hilbert16.CleanRoom.Tools.UniformRegularTaylorTracks
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Uniform scalar normalization on the actual ordinary replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E H : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {V : Segment X I E}

namespace LiftRequest

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform boundedness is first tested on the completed ordinary
replay, before the final correction. The center coefficient bound
is transported at its actual ordinary inputs and the width is the
current pure monomial. The resulting bound is independent of every
subsequent ordinary variation used in the test. -/
theorem OrdinaryReplayReceipt.pre_normalized_bound (R : LiftRequest X I L)
    {accuracy : ℕ} (receipt : R.OrdinaryReplayReceipt V accuracy)
    (calculus : Packages.FormulaPacketClosure source)
    (one : R.mode.power=1) (pure : R.width.unit = .const 1)
    (p l : ℕ) (hp : 1 < p) (large : p < accuracy) (hl : 0 < l)
    (multiple : ∀ t, 1 ≤ t → t ≤ p → t ∣ l)
    (z : Fin H.n) {parent : ℕ} (direction : H.NormalizedDirection parent z p)
    (prior : H.Earlier X)
    (regular : ∀ x ∈ X.field.core.realDomain,
      ambientJet (List.replicate (p-1) (Fin.castAdd H.k z)) (H.slots (Fin.last H.d)).value
        (H.inputAt X prior x) = x R.center.transverseIndex)
    (retained : ∀ i : Fin (H.n+H.k), i ≠ Fin.castAdd H.k z →
      ∃ j : Fin (X.n+X.k), j ≠ R.center.transverseIndex ∧ ∀ x, H.inputAt X prior x i = x j)
    (centerHits : C.Hits)
    (i : Fin (D.d+1)) (nz : ¬ (D.slots i).core.tree.array.IsZero)
    (read : ∀ x ∈ D.field.core.realDomain, (D.slots i).value x =
      H.history.value ((PacketFormula.base (Fin.last H.d) : H.Expression).centerSum z p l (p-1))
        (H.inputAt X prior (X.inputAt Y R.center.2.2.2.1 (C.input x))))
    (root : ∀ x ∈ D.field.core.realDomain,
      R.width.current I (I.inputAt J R.augmented.2.2.2.1 (C.atStart x)) =
        InductionCases.ordinaryCenterScale D i nz l x) :
    ∃ (Q : Endpoint source) (W : Segment X I Q) (tail : Q.Earlier E),
      W.InitialReadings ∧ W.retention=R.retention ∧ V.retention=R.retention ∧
      PacketFormula.BoundedNear Q.anchors.point Q.b (fun x =>
        (H.slots (Fin.last H.d)).value (H.inputAt X prior (W.input x)) /
        R.width.current I (W.atStart x)^p) := by
  obtain ⟨Q,W,O,tail,a,proj,time,pw,ret,retV,reads,opening,lower,
    ⟨s,track⟩,inside,ordinary,selection⟩ := receipt
  let ξ := Fin.castAdd H.k z
  let G := (H.slots (Fin.last H.d)).value
  let F₀ := ambientJet (List.replicate (p-1) ξ) G
  let centerInput := H.inputAt X prior ∘ X.inputAt Y R.center.2.2.2.1 ∘ C.input
  obtain ⟨K,hK,coeff⟩ := InductionCases.ordinary_coefficient_read calculus i nz p l hl multiple z
    centerInput read
  obtain ⟨B,hB,transverse⟩ := opening.uniform_size calculus one
  let K₀ := K*2^p
  obtain ⟨M,hM,bound⟩ := direction.uniform_regular_taylor_tracks hp B K₀ hB.le (by positivity) accuracy large
  refine ⟨Q,W,tail,reads,ret,retV,Q.bounded_of_fixed_free_suffix _ M hM ?_⟩
  intro Z rest fixed
  let q := Q.inputAt Z rest ∘ Z.anchors.point
  let d := a.project ∘ q
  let xI := I.inputAt Z (W.earlier.trans rest) ∘ Z.anchors.point
  let σ := R.width.current I ∘ xI
  let x := centerInput ∘ d
  let y := H.inputAt X prior ∘ W.input ∘ q
  have insideQ : ∀ᶠ t in atTop, q t ∈ Q.field.core.realDomain :=
    Eventually.of_forall fun t => rest.inside _ (Z.anchors.admissible t)
  obtain ⟨trD,insideD⟩ := fixed.projection track inside
  have trY := C.input_tracks trD insideD
  have insideY := insideD.mono fun _ h => centerHits.inside h
  have trX := R.center.2.2.2.1.tracks trY insideY
  have insideX := insideY.mono fun _ h => R.center.2.2.2.1.inside _ h
  have trH := prior.tracks trX insideX
  have insideH := insideX.mono fun _ h => prior.inside _ h
  have trW := W.input_tracks rest.tracks_anchors insideQ
  have insideW := insideQ.mono fun _ h => (reads _ h).1
  have trPhys := prior.tracks trW insideW
  have free : ∀ᶠ t in atTop, y t ∈ frozenSlice id x t := by
    refine Eventually.of_forall fun t j => ?_
    have e := R.physical_free_of_maps W.earlier a proj lower prior (q t) j
    change H.inputAt X prior (W.input (q t)) (Fin.natAdd H.n j) =
      H.inputAt X prior (X.inputAt Y R.center.2.2.2.1 (C.input (a.project (q t)))) (Fin.natAdd H.n j)
    rw [Segment.input,ret]
    exact e
  have near : Tendsto (fun t => y t-x t) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro j
    induction j using Fin.addCases with
    | left j =>
      have u := tendsto_pi_nhds.mp trPhys.2.1 j
      have v := tendsto_pi_nhds.mp trH.2.1 j
      change Tendsto (fun t => y t (Fin.castAdd H.k j)) atTop (𝓝 (H.b j)) at u
      change Tendsto (fun t => x t (Fin.castAdd H.k j)) atTop (𝓝 (H.b j)) at v
      change Tendsto (fun t => y t (Fin.castAdd H.k j)-x t (Fin.castAdd H.k j)) atTop (𝓝 0)
      rw [← sub_self (H.b j)]
      exact u.sub v
    | right j =>
      exact tendsto_const_nhds.congr' (free.mono fun t ht => by
        change (0:ℝ) = y t (Fin.natAdd H.n j)-x t (Fin.natAdd H.n j)
        rw [show y t (Fin.natAdd H.n j)=x t (Fin.natAdd H.n j) from ht j,sub_self])
  have cur : R.currentPower (W.earlier.trans rest)=σ := by
    funext t
    simp [LiftRequest.currentPower,LiftRequest.widthPower,one,σ,xI]
  obtain ⟨decay,pos,_⟩ := opening.current calculus rest
  rw [cur] at decay pos
  have zero : ∀ᶠ t in atTop, F₀ (x t)=0 := by
    filter_upwards [insideX] with t ht
    change ambientJet _ G (H.inputAt X prior (X.inputAt Y R.center.2.2.2.1 (C.input (d t))))=0
    rw [regular _ ht]
    exact (Endpoint.restrict_inputAt R.center.2.2.2.1 R.center.2.2.2.2).2.2.2.2
      _ _ rfl
  have size := transverse Z rest
  have size' : ∀ᶠ t in atTop, |F₀ (y t)|≤B*σ t := by
    filter_upwards [insideW,size] with t ht hs
    change |ambientJet _ G (H.inputAt X prior (W.input (q t)))|≤_
    rw [regular _ ht,Segment.input,ret,Retention.project_eq]
    change |W.atStart (q t) (R.retention.position R.center.transverseIndex)| ≤ B*σ t
    rw [R.position_transverse]
    have eq : xI t = W.atStart (q t) := congrFun (Endpoint.inputAt_trans W.earlier rest) _
    rw [← eq]
    exact hs
  have ratio := ordinary_current_width_ratio calculus W.earlier rest time opening one pure a proj lower fixed track inside
    (ordinary.weaken calculus opening (by omega))
  have ratio' : Tendsto (fun t => InductionCases.ordinaryCenterScale D i nz l (d t)/σ t) atTop (𝓝 1) := by
    apply ratio.congr'
    filter_upwards [insideD] with t ht
    change R.width.current I (I.inputAt J R.augmented.2.2.2.1 (C.atStart (d t)))/σ t = _
    rw [root _ ht]
  have low : ∀ᶠ t in atTop, ∀ j < p-1,
      |ambientJet (List.replicate j ξ) G (x t)| ≤ K₀*σ t^(p-j) := by
    filter_upwards [coeff d _ trD insideD,ratio'.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),pos] with t ht hr hpσ j hj
    let τ := InductionCases.ordinaryCenterScale D i nz l (d t)
    have hτ : 0 < τ := InductionCases.ordinaryCenterScale_pos _ _ _ _ _
    have hb := ht j hj
    change |ambientJet (List.replicate j ξ) G (x t) / τ^(p-j)|≤K at hb
    rw [abs_div,abs_of_pos (pow_pos hτ _),div_le_iff₀ (pow_pos hτ _)] at hb
    have hτ' : τ≤2*σ t := (div_lt_iff₀ hpσ).mp hr |>.le
    calc
      _ ≤ K*τ^(p-j) := hb
      _ ≤ K*(2*σ t)^(p-j) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hτ' _) hK.le
      _ = K*2^(p-j)*σ t^(p-j) := by rw [mul_pow,mul_assoc]
      _ ≤ K₀*σ t^(p-j) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le _ _)) hK.le)
        (pow_nonneg hpσ.le _)
  have other := ordinary Z rest fixed
  rw [cur] at other
  have other' : ∀ᶠ t in atTop, ∀ j ≠ ξ, dist (y t j) (x t j) ≤ σ t^accuracy := by
    filter_upwards [other] with t ht j hj
    have h := R.physical_other_distance proj lower prior z retained (xI t)
      (C.atStart (d t)) j hj
    have eq : xI t = W.atStart (q t) := congrFun (Endpoint.inputAt_trans W.earlier rest) _
    change dist (H.inputAt X prior (W.input (q t)) j) (x t j) ≤ _
    rw [Segment.input,ret,← eq]
    exact h.trans ht
  have result := bound x y _ σ trH insideH free near decay pos zero size' low other'
  filter_upwards [result] with t ht
  change |G (y t) / R.width.current I (W.atStart (q t))^p|≤M
  have eq : xI t = W.atStart (q t) := congrFun (Endpoint.inputAt_trans W.earlier rest) _
  rw [← eq]
  exact ht

#print axioms OrdinaryReplayReceipt.pre_normalized_bound

end LiftRequest
end Hilbert16.CleanRoom
