import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-! # Band reads of the angular response for a selected family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}

/-- At the clear points of the selected family, the estimates of the response give band reads at the original seed marks.
For each accuracy and weight the lead pays the finitely many ordinary limits and free derivatives.
Source: `03-separation.tex:91–101,1376–1394`; `04-calculus.tex:46–77,95–109,494–605`. -/
theorem bandReads_of_selectedAngularBoundsUsing {R W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation K (A.test i)}
    {O : FlagPacketResponse A seed} {leadBound : ℝ} {fixed : Bool} (keeps : O.KeepsJoins)
    (bounds : TargetAngularPacketBoundsAfter R leadBound O (if fixed then some leadBound else none)) :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
      ∀ weight ε : ℝ, 0 < ε → ∃ (far : RateThreshold m) (distance : AngularAccuracyLead (if fixed then some leadBound else none)),
        let lead := AngularAccuracyLead.value (if fixed then some leadBound else none) distance
        0 ≤ lead ∧ CommonFar A far ∧
        ∀ i sign (j : Fin m) (z : ℂ), ClearPoint (A.test i) sign j z →
          (A.test i).workingAnchor - (W.backstep - lead) < z.re →
          ForwardTargetFrom A (W.backstep - lead) far i z →
          ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
            BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
            (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
              BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                (seed i).lift r) := by
  classical
  obtain ⟨M, p, base, L, hM, hp, hL, leBound, commonBase, starts, room, nextRoom, ordinary, converge, decay, seam⟩ := bounds
  refine ⟨M, p, hM, hp, ?_⟩
  have input (i : ι) (z : ℂ) : (O.family.test i).input z = (A.test i).input z := by
    obtain ⟨free, _, _, _, _, value⟩ := O.same_inputs i
    simp only [PacketTest.input, free, value]
  intro weight ε hε
  let AccuracyDistance := AngularAccuracyLead (if fixed then some leadBound else none)
  let value := AngularAccuracyLead.value (if fixed then some leadBound else none)
  let unused := AngularAccuracyLead.choose fixed leadBound
  have unused0 : 0 ≤ value unused := by
    change 0 ≤ AngularAccuracyLead.value _ (AngularAccuracyLead.choose _ _)
    simpa only [AngularAccuracyLead.value_choose] using hL.trans leBound
  -- A single far threshold pays the finitely many requested words.
  have near (word : List (ComplexDerivativeSlot (n + k))) : ∃ (H : RateThreshold m) (L' : AccuracyDistance), 0 ≤ value L' ∧ CommonFar A H ∧
      (word ∈ R.derivatives → OrdinaryDerivativeWord word →
        ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTargetFrom A (W.backstep - value L') base i z → H.Ready (A.test i).path z.re →
          ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value)
              ((O.family.test i).input z)‖ ≤ ε) := by
    by_cases known : word ∈ R.derivatives ∧ OrdinaryDerivativeWord word
    · obtain ⟨H, L', L'0, common, close⟩ := converge word known.1 known.2 ε hε
      exact ⟨H, L', L'0, common, fun _ _ => close⟩
    · exact ⟨⟨[]⟩, unused, unused0, CommonFar.nil (A := A), fun h₁ h₂ => (known ⟨h₁, h₂⟩).elim⟩
  have tiny (pair : List (ComplexDerivativeSlot (n + k)) × Fin k) :
      ∃ (H : RateThreshold m) (L' : AccuracyDistance), 0 ≤ value L' ∧ CommonFar A H ∧
      (pair.1 ∈ R.derivatives → EarliestFreeDerivative (F := F) pair.1 pair.2 →
        ∀ i sign (j : Fin m), j ≤ F.freeNode pair.2 → ∀ z,
          z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTargetFrom A (W.backstep - value L') base i z →
          H.Ready (A.test i).path z.re →
          Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode pair.2) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet pair.1 z‖ ≤ ε) := by
    by_cases known : pair.1 ∈ R.derivatives ∧ EarliestFreeDerivative (F := F) pair.1 pair.2
    · obtain ⟨H, L', L'0, common, close⟩ := decay pair.1 known.1 pair.2 known.2 weight ε hε
      exact ⟨H, L', L'0, common, fun _ _ => close⟩
    · exact ⟨⟨[]⟩, unused, unused0, CommonFar.nil (A := A), fun h₁ h₂ => (known ⟨h₁, h₂⟩).elim⟩
  choose H₁ L₁ nonneg₁ common₁ near using near
  choose H₂ L₂ nonneg₂ common₂ tiny using tiny
  let allLeads : ℝ := L + ((∑ w ∈ R.derivatives, value (L₁ w)) + ∑ w ∈ R.derivatives, ∑ l : Fin k, value (L₂ (w, l)))
  have sum₁_nonneg : 0 ≤ ∑ w ∈ R.derivatives, value (L₁ w) :=
    Finset.sum_nonneg fun w _ => nonneg₁ w
  have sum₂_nonneg : 0 ≤ ∑ w ∈ R.derivatives, ∑ l : Fin k, value (L₂ (w, l)) :=
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun l _ => nonneg₂ (w, l)
  have sum₁ (word) (mem : word ∈ R.derivatives) :
      value (L₁ word) ≤ ∑ w ∈ R.derivatives, value (L₁ w) :=
    Finset.single_le_sum (fun w _ => nonneg₁ w) mem
  have sum₂ (word) (mem : word ∈ R.derivatives) (l : Fin k) :
      value (L₂ (word, l)) ≤ ∑ w ∈ R.derivatives, ∑ l' : Fin k, value (L₂ (w, l')) :=
    (Finset.single_le_sum (f := fun l' => value (L₂ (word, l')))
      (fun l' _ => nonneg₂ (word, l')) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun w => ∑ l' : Fin k, value (L₂ (w, l')))
        (fun w _ => Finset.sum_nonneg fun l' _ => nonneg₂ (w, l')) mem)
  let chooseDistance : (f : Bool) → AngularAccuracyLead (if f then some leadBound else none)
    | true => ()
    | false => allLeads
  let distance := chooseDistance fixed
  let lead := value distance
  have leLead : L ≤ lead := by
    cases fixed
    · change L ≤ allLeads
      dsimp only [allLeads]
      linarith
    · exact leBound
  have leNear (word) (mem : word ∈ R.derivatives) : value (L₁ word) ≤ lead := by
    cases fixed
    · change value (L₁ word) ≤ allLeads
      dsimp only [allLeads]
      linarith [sum₁ word mem]
    · exact le_rfl
  have leFree (word) (mem : word ∈ R.derivatives) (l : Fin k) : value (L₂ (word, l)) ≤ lead := by
    cases fixed
    · change value (L₂ (word, l)) ≤ allLeads
      dsimp only [allLeads]
      linarith [sum₂ word mem l]
    · exact le_rfl
  let words := R.derivatives.toList
  let pairs := words.flatMap fun word => (List.finRange k).map fun l => (word, l)
  let far : RateThreshold m := ⟨base.comparisons ++ (words.flatMap (fun word => (H₁ word).comparisons) ++
    pairs.flatMap (fun pair => (H₂ pair).comparisons))⟩
  refine ⟨far, distance, hL.trans leLead, ?_, fun i sign j z clear strict target => ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact commonBase e h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨word, _, mem⟩ := List.mem_flatMap.mp h
      exact common₁ word e mem
    · obtain ⟨pair, _, mem⟩ := List.mem_flatMap.mp h
      exact common₂ pair e mem
  have targetSum : ForwardTargetFrom A (W.backstep - lead) base i z :=
    ⟨target.1, target.2.1, fun e he => target.2.2 e (List.mem_append_left _ he)⟩
  have targetBase : ForwardTargetFrom A (W.backstep - L) base i z := targetSum.mono (sub_le_sub_left leLead _)
  obtain ⟨here, onFringe⟩ := clear.narrow O ((starts i z targetBase).1 (by linarith [leLead])) keeps
  have tag (l : Fin m) : ((O.evaluation i).raw sign ⟨l.castSucc, 0⟩).lift = (seed i).lift sign l :=
    ((O.evaluation i).raw_lift sign l 0).trans (O.lifts i sign l)
  obtain ⟨r, read⟩ := ((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).representative_at
    (room i sign j z here targetBase) (tag j) (input i z)
  refine ⟨r, ⟨fun word mem ord => ?_, fun word mem ord => ?_, fun word mem l first later => ?_⟩, fun high => ?_⟩
  · rw [← read]
    exact ordinary word mem ord i sign j z here targetBase
  · have h := near word mem ord i sign j z here (targetSum.mono (sub_le_sub_left (leNear word mem) _))
      (fun e he => target.2.2 e (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨word, Finset.mem_toList.mpr mem, he⟩))))
    rwa [read, input] at h
  · have h := tiny (word, l) mem first i sign j later z here (targetSum.mono (sub_le_sub_left (leFree word mem l) _))
      (fun e he => target.2.2 e
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(word, l),
        List.mem_flatMap.mpr ⟨word, Finset.mem_toList.mpr mem, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩, he⟩))))
    rwa [read, ← (O.same_inputs i).2.1] at h
  · have fringe := onFringe high
    have scale : ((O.family.test i).geometry.determination sign j).scale j z =
        ((A.test i).geometry.determination sign j).scale j z := by
      simp only [BandDetermination.scale, O.family_logarithm i sign j z fringe.1]
    have gap (word) (mem : word ∈ R.derivatives) := seam word mem i sign j z fringe targetBase
    refine ⟨fun h => ?_, fun final word mem => ?_⟩
    · obtain ⟨r', read'⟩ := ((O.evaluation i).raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩).representative_at
        (nextRoom i sign j z fringe targetBase h) (tag ⟨j.val + 1, h⟩) (input i z)
      refine ⟨r', fun word mem => ?_⟩
      have h' := gap word mem
      rwa [nextZeroPrefixJet, dif_pos h, read, read', scale] at h'
    · have h' := gap word mem
      rwa [nextZeroPrefixJet, dif_neg (by omega), read, input, scale] at h'

theorem bandReads_of_selectedAngularBounds {R W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation K (A.test i)}
    {O : FlagPacketResponse A seed} {leadBound : ℝ} (keeps : O.KeepsJoins)
    (bounds : TargetAngularPacketBoundsAfter R leadBound O) :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
      ∀ weight ε : ℝ, 0 < ε → ∃ (far : RateThreshold m) (lead : ℝ), 0 ≤ lead ∧ CommonFar A far ∧
        ∀ i sign (j : Fin m) (z : ℂ), ClearPoint (A.test i) sign j z →
          (A.test i).workingAnchor - (W.backstep - lead) < z.re →
          ForwardTargetFrom A (W.backstep - lead) far i z →
          ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
            BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
            (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
              BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                (seed i).lift r) :=
  bandReads_of_selectedAngularBoundsUsing (fixed := false) keeps bounds

#print axioms bandReads_of_selectedAngularBoundsUsing
#print axioms bandReads_of_selectedAngularBounds

end Hilbert16.CleanRoom
