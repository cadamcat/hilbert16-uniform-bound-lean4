import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.AngularJetThresholds
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.AskedAllBands
import Hilbert16.CleanRoom.Calculus.AskedReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.RealRays
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Retest.FormalArray
/-! # Angular estimates read at far real points

The angular law of one scalar gives an evaluation on every family of its working request. At the real
points beyond a common threshold its raws are read in the first band. The ordinary jets are bounded
and close to those of the limiting coefficient, and a jet with a free derivative is smaller than every
power of the earliest free scale in it.
Source: `04-calculus.tex:46–77,95–109,197–205,540–605,675–687`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The root raws of one scalar along the real points of a family, with the angular estimates of the
requested derivative words at a given bound, a given lead beyond the cut at each weight and accuracy.
Source: `04-calculus.tex:46–77,540–605,675–687`. -/
structure AngularRealReads (K : PacketCore Tag F n b) (R W : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation K (A.test i)) (bound : ℝ)
    (lead : ℝ → ℝ → ℝ) where
  tests : ControlledPacketTests F b W ι
  evaluation : ∀ i, PacketEvaluation K (tests.test i)
  same : ∀ i, (A.test i).SameInputs (tests.test i)
  lifts : ∀ i sign j, (evaluation i).lift sign j = (seed i).lift sign j
  small : ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
    ∀ i (t : ℝ), (A.test i).workingAnchor - W.backstep + lead weight ε < t → ForwardTarget A far i (t : ℂ) → ∀ sign,
      (t : ℂ) ∈ (evaluation i).domain sign (PacketLabel.root m) ∧
      ∀ word ∈ R.derivatives,
        (OrdinaryDerivativeWord word →
          ‖((evaluation i).raw sign (PacketLabel.root m)).jet word (t : ℂ)‖ ≤ bound ∧
          ‖((evaluation i).raw sign (PacketLabel.root m)).jet word (t : ℂ) -
            complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value)
              ((A.test i).input (t : ℂ))‖ ≤ ε) ∧
        ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
          Real.exp (weight * (A.test i).path.referenceLog (F.freeNode l) t) *
            ‖((evaluation i).raw sign (PacketLabel.root m)).jet word (t : ℂ)‖ ≤ ε

/-- The angular law of a scalar over a chart reads it at the far real points of every family of one working request
which the chart carries: one bound of the orders of the working requests is fixed with the words and orders of the
request, and below every positive ceiling the request without retained joins and with its angles lowered below the
ceiling is answered at a working request with a backstep at least that of the request. For every set of controls the bound and the
lead at each weight and accuracy are fixed before the families within these controls.
Source: `03-separation.tex:91–101`; `04-calculus.tex:40–77,128–134,197–205,540–605,675–687`. -/
theorem AngularChartLaw.realReads {Tag' : Type} {chart : PacketCore Tag' F n b} {power : ℝ}
    (law : AngularChartLaw K chart power mark) (R : PacketRequest m n k b) (germ : OrdinaryRequirementsAtGerm R) :
    ∃ bound : ℕ, ∀ (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j),
      ∃ (D : PacketData K) (prepared : PacketRequest m n k b),
      let W := (D.plan prepared).working
      W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ R.backstep ≤ W.backstep ∧
      (R.lowered ceiling positive).Refines W ∧ CarriedOn D chart power ∧
      ∀ hard : FamilyControls m, ∃ (M : ℝ) (lead : ℝ → ℝ → ℝ),
      0 < M ∧ (∀ weight ε, 0 ≤ lead weight ε) ∧
      let reference := W.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)
      let fit := W.refines_familyAdmission (D.familyReserve_nonnegative prepared)
      ∀ {ι : Type} (B : ControlledPacketTests F b reference ι),
      let A := B.weaken fit rfl
      ∀ seed : ∀ i, PacketFlagEvaluation K (A.test i), B.WithinControls hard →
        Nonempty (OrdinaryTaylorControl B reference.taylorOrder) → D.carrier.Carries B →
          (∀ i, (seed i).lift = mark (A.test i).path.freeLog) → Nonempty (AngularRealReads K R W A seed M lead) := by
  classical
  obtain ⟨D, continuation, carrier, _, _, _, full, estimates⟩ := law
  obtain ⟨bound, _, _, answer⟩ := estimates R.withoutJoins germ R.withoutJoins.orderBound
  refine ⟨bound, fun ceiling cpos => ?_⟩
  obtain ⟨demand, prepared, cut, working, asked⟩ := answer (R.lowered ceiling cpos)
    (R.lowered_keeps ceiling cpos) R.withoutJoins.ordersBelow_orderBound
    (fun j hj => absurd hj (Finset.notMem_empty j)) (gapTransitionsAtJoins_of_empty rfl)
  have into := asked.refines
  obtain ⟨_, _, _, _, _, _, _, _, serve⟩ := asked
  let W := (D.plan prepared).working
  refine ⟨D, prepared, working.1, working.2.1, working.2.2.1, into, carrier, fun hard => ?_⟩
  obtain ⟨leads, serve⟩ := serve hard
  -- one lead for the bounds and all the requested accuracies, before the family
  let lead : ℝ → ℝ → ℝ := fun weight ε => leads.lead + ((∑ w ∈ R.derivatives, leads.limitLead w ε) +
    ∑ w ∈ R.derivatives, ∑ l : Fin k, leads.freeLead w l weight ε)
  have nonneg₁ (ε : ℝ) : 0 ≤ ∑ w ∈ R.derivatives, leads.limitLead w ε :=
    Finset.sum_nonneg fun w _ => leads.limitLead_nonneg w ε
  have nonneg₂ (weight ε : ℝ) : 0 ≤ ∑ w ∈ R.derivatives, ∑ l : Fin k, leads.freeLead w l weight ε :=
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun l _ => leads.freeLead_nonneg w l weight ε
  refine ⟨leads.bound, lead, leads.bound_pos,
    fun weight ε => add_nonneg leads.lead_nonneg (add_nonneg (nonneg₁ ε) (nonneg₂ weight ε)),
    ?_⟩
  intro reference fit ι B A seed hardB taylor carried marks
  obtain ⟨control⟩ := taylor
  let rateReference := RateFamily.rateFamily B
  let rateReading := rateReference.weaken fit rfl
  have carriedRate : D.carrier.Carries rateReference :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have angular := (RateFamily.withinControls hardB).inAngularRooms
  have admitted : D.Admits prepared rateReading :=
    ⟨ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular,
      CarriedFamily.weaken carriedRate fit (fun _ => rfl),
      PreparedBefore.ofLiteral (D.familyReserve_nonnegative prepared) rateReference ⟨angular, carriedRate⟩ fit⟩
  obtain ⟨O, _, _, _, _, _, _, _, bounds, _⟩ := serve ι rateReference seed
    (full.covers prepared rateReading) (RateFamily.withinControls hardB) carriedRate marks rateReading.cap_control
    (continuation.rooms.selected_angular prepared ι rateReading admitted seed) control
    (fun _ he => (rateGapThreshold_shape B he).1)
  obtain ⟨base, commonBase, starts, room, _, ordinary, converge, decay, _⟩ := bounds
  have root : (⟨K.firstBand.castSucc, 0⟩ : PacketLabel m) = PacketLabel.root m := zeroPrefix_root K.firstBand_zero
  have input (i : ι) (z : ℂ) : (O.family.test i).input z = (A.test i).input z := by
    obtain ⟨free, _, _, _, _, value⟩ := O.same_inputs i
    change _ = ((rateReference.weaken fit rfl).test i).input z
    simp only [PacketTest.input, free, value]
  have usable (i : ι) (t : ℝ) (past : (A.test i).workingAnchor - (W.backstep - leads.lead) < t)
      (target : ForwardTargetFrom (RateFamily.rateFamily A) (W.backstep - leads.lead) base i (t : ℂ)) (sign : Bool) :
      (t : ℂ) ∈ usablePacketBand (O.family.test i) sign K.firstBand := by
    let G := (O.family.test i).geometry
    have late : (G.room sign K.firstBand).start < t := by
      have h := (starts i (t : ℂ) target).1 (by rw [Complex.ofReal_re]; exact past) sign K.firstBand
      rwa [Complex.ofReal_re] at h
    refine ⟨G.root_ray K.firstBand K.firstBand_zero sign t late, ?_⟩
    have collar := (G.room sign K.firstBand).collar_small t late
    have order := (G.room sign K.firstBand).ordered t late
    have side := (G.room sign K.firstBand).side_positive t late
    have width := (G.room sign K.firstBand).collar_positive t late
    change signedHeight sign (t : ℂ) ≤ (G.room sign K.firstBand).side (t : ℂ).re
    rw [Complex.ofReal_re, show signedHeight sign (t : ℂ) = 0 by simp [signedHeight]]
    linarith only [collar.1, order.2.1, side, width]
  refine ⟨{
    tests := O.family
    evaluation := O.evaluation
    same := O.same_inputs
    lifts := O.lifts
    small := fun weight ε hε => ?_ }⟩
  -- one threshold for all the requested words
  have near (word : List (ComplexDerivativeSlot (n + k))) : ∃ H : RateThreshold m, CommonFar A H ∧
      (word ∈ R.derivatives → OrdinaryDerivativeWord word →
        ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTargetFrom (RateFamily.rateFamily A) (W.backstep - leads.limitLead word ε) base i z →
          H.Ready (A.test i).path z.re →
          ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value)
              ((O.family.test i).input z)‖ ≤ ε) := by
    by_cases known : word ∈ R.derivatives ∧ OrdinaryDerivativeWord word
    · obtain ⟨H, common, close⟩ := converge word known.1 known.2 ε hε
      exact ⟨H, common, fun _ _ => close⟩
    · exact ⟨⟨[]⟩, CommonFar.nil (A := A), fun h₁ h₂ => (known ⟨h₁, h₂⟩).elim⟩
  have tiny (pair : List (ComplexDerivativeSlot (n + k)) × Fin k) : ∃ H : RateThreshold m, CommonFar A H ∧
      (pair.1 ∈ R.derivatives → EarliestFreeDerivative (F := F) pair.1 pair.2 →
        ∀ i sign (j : Fin m), j ≤ F.freeNode pair.2 → ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTargetFrom (RateFamily.rateFamily A) (W.backstep - leads.freeLead pair.1 pair.2 weight ε) base i z →
          H.Ready (A.test i).path z.re →
          Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode pair.2) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet pair.1 z‖ ≤ ε) := by
    by_cases known : pair.1 ∈ R.derivatives ∧ EarliestFreeDerivative (F := F) pair.1 pair.2
    · obtain ⟨H, common, close⟩ := decay pair.1 known.1 pair.2 known.2 weight ε hε
      exact ⟨H, common, fun _ _ => close⟩
    · exact ⟨⟨[]⟩, CommonFar.nil (A := A), fun h₁ h₂ => (known ⟨h₁, h₂⟩).elim⟩
  choose H₁ common₁ near using near
  choose H₂ common₂ tiny using tiny
  have sum₁ (word) (mem : word ∈ R.derivatives) :
      leads.limitLead word ε ≤ ∑ w ∈ R.derivatives, leads.limitLead w ε :=
    Finset.single_le_sum (fun w _ => leads.limitLead_nonneg w ε) mem
  have sum₂ (word) (mem : word ∈ R.derivatives) (l : Fin k) :
      leads.freeLead word l weight ε ≤ ∑ w ∈ R.derivatives, ∑ l' : Fin k, leads.freeLead w l' weight ε :=
    (Finset.single_le_sum (f := fun l' => leads.freeLead word l' weight ε)
      (fun l' _ => leads.freeLead_nonneg word l' weight ε) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun w => ∑ l' : Fin k, leads.freeLead w l' weight ε)
        (fun w _ => Finset.sum_nonneg fun l' _ => leads.freeLead_nonneg w l' weight ε) mem)
  have below₁ := nonneg₁ ε
  have below₂ := nonneg₂ weight ε
  have below₀ := leads.lead_nonneg
  have hL : lead weight ε = leads.lead + ((∑ w ∈ R.derivatives, leads.limitLead w ε) +
      ∑ w ∈ R.derivatives, ∑ l : Fin k, leads.freeLead w l weight ε) := rfl
  let words := R.derivatives.toList
  let pairs := words.flatMap fun word => (List.finRange k).map fun l => (word, l)
  let far : RateThreshold m := ⟨base.comparisons ++ (words.flatMap (fun word => (H₁ word).comparisons) ++
    pairs.flatMap (fun pair => (H₂ pair).comparisons))⟩
  refine ⟨far, ?_, fun i t past target sign => ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact commonBase e h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨word, _, mem⟩ := List.mem_flatMap.mp h
      exact common₁ word e mem
    · obtain ⟨pair, _, mem⟩ := List.mem_flatMap.mp h
      exact common₂ pair e mem
  have targetSum : ForwardTargetFrom (RateFamily.rateFamily A) (W.backstep - lead weight ε) base i (t : ℂ) :=
    ForwardTargetFrom.rateFamily ⟨by rw [Complex.ofReal_re]; linarith, target.2.1,
      fun e he => target.2.2 e (List.mem_append_left _ he)⟩
  have targetBase : ForwardTargetFrom (RateFamily.rateFamily A) (W.backstep - leads.lead) base i (t : ℂ) :=
    targetSum.mono (by linarith)
  have ready : far.Ready (A.test i).path t := by simpa only [Complex.ofReal_re] using target.2.2
  have here := usable i t (by linarith) targetBase sign
  rw [← root]
  refine ⟨room i sign K.firstBand (t : ℂ) here targetBase, fun word mem => ⟨fun ord => ⟨?_, ?_⟩, fun l first => ?_⟩⟩
  · exact ordinary word mem ord i sign K.firstBand (t : ℂ) here targetBase
  · have h := near word mem ord i sign K.firstBand (t : ℂ) here (targetSum.mono (by linarith [sum₁ word mem]))
      (fun e he => ready e (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨word, Finset.mem_toList.mpr mem, he⟩))))
    rwa [input] at h
  · have h := tiny (word, l) mem first i sign K.firstBand (by rw [Fin.le_def, K.firstBand_zero]; exact Nat.zero_le _)
      (t : ℂ) here (targetSum.mono (by linarith [sum₂ word mem l])) (fun e he => ready e
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(word, l),
        List.mem_flatMap.mpr ⟨word, Finset.mem_toList.mpr mem, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩, he⟩))))
    rwa [Complex.ofReal_re, ← (O.same_inputs i).2.1] at h

#print axioms AngularChartLaw.realReads

end Hilbert16.CleanRoom
