import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-! # One angular threshold for the finite derivative request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {flags : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A flags}

/-- The finitely many requested ordinary and earliest-free jet bounds hold
past one common threshold for the chosen weight and accuracy, on the same
selected response. Source: `04-calculus.tex:46–77,540–605`. -/
theorem TargetAngularPacketBounds.commonJetThreshold (h : TargetAngularPacketBounds O)
    (weight η : ℝ) (positive : 0 < η) :
    ∃ (M : ℝ) (far : RateThreshold m), 0 < M ∧ CommonFar A far ∧ ResponseAtTargets O far ∧
      ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (O.family.test i) sign j →
        ForwardTarget A far i z →
        z ∈ (O.evaluation i).domain sign ⟨j.castSucc, 0⟩ ∧
        ∀ word ∈ R.derivatives,
          (OrdinaryDerivativeWord word → ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ M) ∧
          ∀ l : Fin k, EarliestFreeDerivative (F := F) word l → j ≤ F.freeNode l →
            Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode l) z.re) *
              ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ η := by
  classical
  obtain ⟨M, p, base, hM, hp, covers, own, ownRoom, _, ordinary, _, decay, _⟩ := h
  let Pair := {word // word ∈ R.derivatives} × Fin k
  have existsCut (pair : Pair) : ∃ cutoff : RateThreshold m, CommonFar A cutoff ∧
      (EarliestFreeDerivative (F := F) pair.1.val pair.2 →
        ∀ i sign (j : Fin m), j ≤ F.freeNode pair.2 → ∀ z,
          z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTarget A base i z → cutoff.Ready (A.test i).path z.re →
          Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode pair.2) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet pair.1.val z‖ ≤ η) := by
    by_cases first : EarliestFreeDerivative (F := F) pair.1.val pair.2
    · obtain ⟨H, named, read⟩ := decay pair.1.val pair.1.property pair.2 first weight η positive
      exact ⟨H, named, fun _ => read⟩
    · exact ⟨⟨[]⟩, CommonFar.nil (A := A), fun absent => (first absent).elim⟩
  choose cutoff named read using existsCut
  let requested : List Pair := ((R.derivatives.attach).product (Finset.univ : Finset (Fin k))).toList
  let extra : RateThreshold m := ⟨requested.flatMap (fun pair => (cutoff pair).comparisons)⟩
  have extraCommon : CommonFar A extra := by
    intro comparison inExtra
    obtain ⟨pair, _, found⟩ := List.mem_flatMap.mp inExtra
    exact named pair comparison found
  let far : RateThreshold m := ⟨base.comparisons ++ extra.comparisons⟩
  refine ⟨M, far, hM, covers.append extraCommon, fun i z hit => ?_, ?_⟩
  · exact own i z hit.left
  · intro i sign j z placed hit
    have left : ForwardTarget A base i z := hit.left
    refine ⟨ownRoom i sign j z placed left, ?_⟩
    intro word inRequest
    refine ⟨fun isOrdinary => ordinary word inRequest isOrdinary i sign j z placed left, ?_⟩
    intro l earliest earlier
    let pair : Pair := (⟨word, inRequest⟩, l)
    have mem : pair ∈ requested := Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩)
    have ready : (cutoff pair).Ready (A.test i).path z.re := by
      intro comparison present
      exact hit.2.2 comparison (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pair, mem, present⟩))
    exact read pair earliest i sign j earlier z placed left ready

#print axioms TargetAngularPacketBounds.commonJetThreshold

end Hilbert16.CleanRoom
