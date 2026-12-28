import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceFormulaRequested
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFactorBaseLoss
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Common affine source-coefficient bounds for the displayed request -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A member of a real list is at most the maximum of the values of the
function over that list. -/
private theorem le_foldr_max_of_mem {α : Type} (g : α → ℝ) :
    ∀ (l : List α) (c : ℝ) (a : α), a ∈ l →
      g a ≤ l.foldr (fun a acc => max (g a) acc) c := by
  intro l
  induction l with
  | nil => intro c a ha; cases ha
  | cons b t ih =>
    intro c a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_max_left _ _
    · exact le_trans (ih c a ha) (le_max_right _ _)

/-- The initial value of a real maximum is at most the maximum. -/
private theorem le_foldr_max_seed {α : Type} (g : α → ℝ) :
    ∀ (l : List α) (c : ℝ), c ≤ l.foldr (fun a acc => max (g a) acc) c := by
  intro l
  induction l with
  | nil => intro c; exact le_rfl
  | cons b t ih => intro c; exact le_trans (ih c) (le_max_right _ _)

/-- A member of a natural-number list is at most its maximum. -/
private theorem nat_le_foldr_max :
    ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.foldr max 0 := by
  intro l
  induction l with
  | nil => intro a ha; cases ha
  | cons b t ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_max_left _ _
    · exact le_trans (ih a ha) (le_max_right _ _)

/-- The two affine loss constants are finite maxima over the requested output
labels and actual main occurrences. Each Taylor factor is paid at the
owner and region of that occurrence.
Source: 04-calculus.tex:95–109,315–367,407–452. -/
theorem displayedSourceFactors_uniformLoss {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ K' : ℝ, 0 ≤ K' ∧
      ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ H : RateThreshold m,
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c H →
      ∀ (sign : Bool) (band : Fin m) (alpha : Space band.val),
      (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).RequestedMainLabel
        sign ⟨band.castSucc, alpha⟩ →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).derivatives →
      ∀ (s : PacketSourceIndex B.toUniformPacketBounds), s.sign = sign → s.band = band →
      ∀ (S : TaylorRoom C sign band (displayedTerms C gamma sign band alpha))
        (V : TaylorSourceRealization S), S.room.lift = (E s.member).lift sign band →
      ∀ q ∈ formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word,
      ∀ (z : ℂ), z ∈ s.active → H.Ready (A.test s.member).path z.re →
      (A.test s.member).MainDemandAt (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q)
        sign ⟨band.castSucc, alpha⟩ z →
      (A.test s.member).input z ∈ S.domain →
        logPlusNorm (q.factor.eval V.valuation ((A.test s.member).input z)) ≤
          K * (eta * s.term.cost z + c) + K' := by
  classical
  -- A common bound on the lengths of the requested derivative words.
  let N : ℕ := ((displayedSourceRequest F C gamma scaleCoeff scaleRep R).derivatives.toList.map
    List.length).foldr max 0
  -- The original linear coefficient for each requested source label.
  let f : Bool × PacketLabel m → ℝ := fun p =>
    if h : p.2.1.val < m then
      Classical.choose (sourceTaylorFactor_baseLoss (Q := Q) B p.1 ⟨p.2.1.val, h⟩
        (displayedTerms C gamma p.1 ⟨p.2.1.val, h⟩ p.2.2) N)
    else 1
  -- The matching offset from the same Taylor bound.
  let f' : Bool × PacketLabel m → ℝ := fun p =>
    if h : p.2.1.val < m then
      Classical.choose (Classical.choose_spec
        (sourceTaylorFactor_baseLoss (Q := Q) B p.1 ⟨p.2.1.val, h⟩
          (displayedTerms C gamma p.1 ⟨p.2.1.val, h⟩ p.2.2) N)).2
    else 0
  let W := displayedMergeRequest F C gamma scaleCoeff scaleRep R Q
  let keys := displayedFactorKeys W.labels W.domainUses
  let K : ℝ := keys.foldr (fun p acc => max (f p) acc) 1
  let K' : ℝ := keys.foldr (fun p acc => max (f' p) acc) 0
  refine ⟨K, le_foldr_max_seed f _ 1, K', le_foldr_max_seed f' _ 0, ?_⟩
  intro eta c heta hc H hB sign band alpha hlabel word hword s hsign hband S V hlift q hq z hz hH main hin
  have indexed : (sign, ⟨band.castSucc, alpha⟩) ∈ keys := mem_displayedFactorKeys hlabel
  have hword_src : word ∈
      (displayedSourceRequest F C gamma scaleCoeff scaleRep R).derivatives := hword
  have hwordQ : word ∈ Q.derivatives := h_src.2.2.1 hword_src
  have hlen : word.length ≤ N := by
    have hmem : word.length ∈
        ((displayedSourceRequest F C gamma scaleCoeff scaleRep R).derivatives.toList.map
          List.length) :=
      List.mem_map.mpr ⟨word, Finset.mem_toList.mpr hword_src, rfl⟩
    exact nat_le_foldr_max _ _ hmem
  have hatoms : ∀ a ∈ (sourceTaylorSeriesFormula C sign band
      (displayedTerms C gamma sign band alpha)).atoms, RequestedSourceObject Q sign band a :=
    sourceDisplayedFormula_requested_of_occurrence C gamma scaleCoeff scaleRep h_src sign band alpha hlabel
  have demand : ∀ a ∈ (sourceTaylorSeriesFormula C sign band
      (displayedTerms C gamma sign band alpha)).atoms, (A.test s.member).SourceDemandAt a z := by
    intro a ha
    rcases (sourceTaylorSeriesFormula_scope C sign band
      (displayedTerms C gamma sign band alpha)).2 a ha with ⟨l, rfl⟩ | ⟨l, β, hb, rfl⟩
    · trivial
    · exact displayed_background_at_occurrence F C gamma scaleCoeff scaleRep h_src
        (fun _ _ _ => Set.Subset.rfl) main (f := (l, β)) (Or.inl hb)
  have hchoose := Classical.choose_spec (sourceTaylorFactor_baseLoss (Q := Q) B sign band
    (displayedTerms C gamma sign band alpha) N)
  have hbound := (Classical.choose_spec hchoose.2).2 eta c heta hc H hB
    s hsign hband S V hlift word hlen hwordQ hatoms q hq z hz hH demand hin
  have hfval : f (sign, ⟨band.castSucc, alpha⟩) =
      Classical.choose (sourceTaylorFactor_baseLoss (Q := Q) B sign band
        (displayedTerms C gamma sign band alpha) N) := by
    unfold f
    rw [dif_pos (show ((sign, ⟨band.castSucc, alpha⟩) : Bool × PacketLabel m).2.1.val < m
      from band.isLt)]
  have hf'val : f' (sign, ⟨band.castSucc, alpha⟩) =
      Classical.choose (Classical.choose_spec (sourceTaylorFactor_baseLoss (Q := Q) B sign band
        (displayedTerms C gamma sign band alpha) N)).2 := by
    unfold f'
    rw [dif_pos (show ((sign, ⟨band.castSucc, alpha⟩) : Bool × PacketLabel m).2.1.val < m
      from band.isLt)]
  rw [← hf'val, ← hfval] at hbound
  have hnonneg : 0 ≤ eta * s.term.cost z + c := by
    have hcost : 0 < s.term.cost z := s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2
    exact add_nonneg (mul_nonneg heta hcost.le) hc
  exact hbound.trans (add_le_add
    (mul_le_mul_of_nonneg_right
      (le_foldr_max_of_mem f _ 1 _ indexed) hnonneg)
    (le_foldr_max_of_mem f' _ 0 _ indexed))

end Hilbert16.ExponentialMonomial
