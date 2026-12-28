import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.ClockComparison
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.FiniteDecay
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.LocalJetBound
import Hilbert16.OneRateLayers.ChartResponse
/-! # Finite requests and their common numerical thresholds -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem eventuallyAnd
    {ι : Type} {R : PacketRequest m n k b} (T : ControlledPacketTests F b R ι)
    {P Q : ℝ → RateThreshold m → Prop}
    (hP : EventuallyInThreshold T P) (hQ : EventuallyInThreshold T Q) :
    EventuallyInThreshold T (fun K H => P K H ∧ Q K H) := by
  rcases hP with ⟨K₁, H₁, h₁, hp⟩
  rcases hQ with ⟨K₂, H₂, h₂, hq⟩
  refine ⟨max K₁ K₂, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h₁ e he
    · exact h₂ e he
  · intro K H hK hH
    have hKeep₁ : ∀ e ∈ H₁.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append_left _ he)
    have hKeep₂ : ∀ e ∈ H₂.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append_right _ he)
    exact ⟨hp K H (le_trans (le_max_left _ _) hK) hKeep₁,
      hq K H (le_trans (le_max_right _ _) hK) hKeep₂⟩

theorem eventuallyForallMem
    {ι : Type} {R : PacketRequest m n k b} (T : ControlledPacketTests F b R ι)
    {β : Type} (L : List β) (P : ∀ t, t ∈ L → ℝ → RateThreshold m → Prop)
    (h : ∀ t ht, EventuallyInThreshold T (P t ht)) :
    EventuallyInThreshold T (fun K H => ∀ t ht, P t ht K H) := by
  induction L with
  | nil =>
      refine ⟨0, ⟨[]⟩, ?_, ?_⟩
      · intro e he
        simp at he
      · intro K H hK hKeep t ht
        simp at ht
  | cons t L ih =>
      have htail : ∀ t' ht', EventuallyInThreshold T (P t' (List.mem_cons_of_mem t ht')) := by
        intro t' ht'
        exact h t' (List.mem_cons_of_mem t ht')
      have eTail := ih (fun t' ht' => P t' (List.mem_cons_of_mem t ht')) htail
      have eHead := h t List.mem_cons_self
      rcases eventuallyAnd T eHead eTail with ⟨K₀, H₀, hExpr, hBoth⟩
      refine ⟨K₀, H₀, hExpr, ?_⟩
      intro K H hK hKeep t' ht'
      have hb := hBoth K H hK hKeep
      rcases List.mem_cons.mp ht' with heq | hmem
      · subst t'
        exact hb.1
      · exact hb.2 t' hmem

theorem labelComponents {m : ℕ}
    (l : Bool × PacketLabel m) {sign : Bool} {j : Fin m} {α : Space j.val}
    (hband : l.2.1.val < m) (heq : l = (sign, ⟨j.castSucc, α⟩)) :
    sign = l.1 ∧ j = ⟨l.2.1.val, hband⟩ ∧ HEq α l.2.2 := by
  let j₀ : Fin m := ⟨l.2.1.val, hband⟩
  let α₀ : Space j₀.val := l.2.2
  have hlabel : l = (l.1, ⟨j₀.castSucc, α₀⟩) := by
    apply Prod.ext rfl
    apply Sigma.ext
    · exact Fin.ext rfl
    · rfl
  have hpair : (l.1, (⟨j₀.castSucc, α₀⟩ : PacketLabel m)) =
      (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) := hlabel.symm.trans heq
  have hsig : (⟨j₀.castSucc, α₀⟩ : PacketLabel m) = ⟨j.castSucc, α⟩ :=
    congrArg Prod.snd hpair
  have hindex := (Sigma.mk.inj_iff.mp hsig).1
  have hj : j = j₀ := by
    apply Fin.ext
    simpa [j₀] using congrArg Fin.val hindex.symm
  have hα : HEq α l.2.2 := (Sigma.mk.inj_iff.mp hsig).2.symm
  exact ⟨(congrArg Prod.fst hpair).symm, hj, hα⟩

theorem chartComparison_mem
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {e : RateExpression m × ℝ}
    (he : ChartComparison e) :
    ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  rcases he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
  · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, hj.trans hte.symm⟩
  · obtain ⟨t, ht, hte⟩ := T.gap_comparisons i j hij
    exact ⟨t, ht, hj.trans hte.symm⟩

/-- A finite derivative request has one product-rule constant for all its words and slots. -/
theorem request_product_constant {d : ℕ} (V : Finset (List (ComplexDerivativeSlot d))) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ w ∈ V, ∀ t : Fin d, correctionProductConstant w t ≤ B := by
  classical
  let B : ℝ := 1 + ∑ w ∈ V, ∑ t : Fin d, correctionProductConstant w t
  have hsum (w : List (ComplexDerivativeSlot d)) :
      0 ≤ ∑ t : Fin d, correctionProductConstant w t :=
    Finset.sum_nonneg (fun t _ => correctionProductConstant_nonneg w t)
  have htotal : 0 ≤ ∑ w ∈ V, ∑ t : Fin d, correctionProductConstant w t :=
    Finset.sum_nonneg (fun w _ => hsum w)
  refine ⟨B, by dsimp [B]; linarith, ?_⟩
  intro w hw t
  have ht : correctionProductConstant w t ≤ ∑ q : Fin d, correctionProductConstant w q :=
    Finset.single_le_sum (fun q _ => correctionProductConstant_nonneg w q) (Finset.mem_univ t)
  have hv : (∑ q : Fin d, correctionProductConstant w q) ≤
      ∑ v ∈ V, ∑ q : Fin d, correctionProductConstant v q :=
    Finset.single_le_sum (f := fun v => ∑ q : Fin d, correctionProductConstant v q)
      (fun v _ => hsum v) hw
  dsimp [B]
  linarith

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
