import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveB.TerminalData
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Admissibility of the terminal data of residual charge data -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.AdditiveA

private def complexifyCLM (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun j =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj j)

@[simp]
private theorem complexifyCLM_apply (d : ℕ) (x : Space d) :
    complexifyCLM d x = complexify x := by
  ext j
  rfl

private def boundedCLM (d : ℕ) : (ℝ × Space d) →L[ℝ] (ℂ × ComplexSpace d) :=
  (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).prodMap (complexifyCLM d)

@[simp]
private theorem boundedCLM_apply (d : ℕ) (z : ℝ × Space d) :
    boundedCLM d z = ((z.1 : ℂ), complexify z.2) := by
  rcases z with ⟨q, y⟩
  refine Prod.ext ?_ ?_
  · rfl
  · exact complexifyCLM_apply d y

private theorem real_mem_additiveInnerRoom {threshold angle : ℝ} (hθ : 1 < threshold)
    (hangle : 0 < angle) {q : ℝ} (hq : threshold < q) (upper : Bool) :
    (q : ℂ) ∈ additiveInnerRoom threshold angle upper := by
  dsimp [additiveInnerRoom]
  have hq_pos : 0 < q := lt_trans (by linarith) hq
  have hprod : 0 < angle * q := mul_pos hangle hq_pos
  refine ⟨by simp [hq], ?_⟩
  cases upper
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_zero]
    linarith
  · simp only [↓reduceIte]
    linarith

/- Proof sketch. `X.terminal.large word sign n π κ` vanishes unless `π ∈ X.prefactors word sign n`
(definition `AdditiveChargeData.terminal`, an `if`), so the prefactor sets are contained in finite
`Finset`s; the same for `bounded` with `X.boundedPrefactors`. For analyticity at
`y ∈ additiveBBoundedClosure C`: if the condition of the `if` fails the function is the
constant `0`; otherwise it is `X.formal … ∘ complexify` (resp. `(q, y) ↦ X.boundedFormal … (q : ℂ)
(complexify y)`), where `complexify` is the restriction of a continuous `ℝ`-linear map, `X.formal …`
is `ℂ`-analytic on the open `X.room ∋ complexify y` (`formal_analytic`, `hroom`), hence
`ℝ`-analytic there (`AnalyticAt.restrictScalars`), and the composition is analytic
(`AnalyticAt.comp`); the condition is locally constant in `y`, so `AnalyticAt.congr` with
`Filter.Eventually.of_forall` applies. For the bounded coefficients, `(q : ℂ) ∈ additiveInnerRoom`
for real `q ≥ C.threshold > X.threshold` (`hθ`; the imaginary part is `0 > -(angle * q)`),
and `boundedFormal_analytic` on the open product. -/
/-- The terminal data of charge data of a residual certificate are admissible as soon as the
threshold of the data is below that of the certificate and the room of the data contains the
complexified closed bounded box. Source: `06-additive.tex:1173–1252`. -/
theorem additiveB_chargeTerminal_admissible {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (X : AdditiveChargeData K (.additiveB S C))
    (hθ : X.threshold < C.threshold)
    (hroom : ∀ y ∈ additiveBBoundedClosure C, complexify y ∈ X.room) :
    AdditiveBTerminalAdmissible X.terminal C := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro word sign n
    have h_sub : {π | ∃ κ, X.terminal.large word sign n π κ ≠ 0} ⊆
        (X.prefactors word sign n : Set _) := by
      intro π hπ
      dsimp at hπ
      rcases hπ with ⟨κ, hκ⟩
      by_contra hnot
      apply hκ
      ext y
      dsimp [AdditiveChargeData.terminal]
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hnot h1
    exact (X.prefactors word sign n).finite_toSet.subset h_sub
  · intro word sign n
    have h_sub : {π | ∃ κ, X.terminal.bounded word sign n π κ ≠ 0} ⊆
        (X.boundedPrefactors word sign n : Set _) := by
      intro π hπ
      dsimp at hπ
      rcases hπ with ⟨κ, hκ⟩
      by_contra hnot
      apply hκ
      ext q y
      dsimp [AdditiveChargeData.terminal]
      rw [if_neg]
      exact hnot
    exact (X.boundedPrefactors word sign n).finite_toSet.subset h_sub
  · intro word sign n π κ y hy
    by_cases hP : π ∈ X.prefactors word sign n ∧ X.denominator ∣ κ 1 ∧ X.denominator ∣ κ 2
    · have h_eq : X.terminal.large word sign n π κ =
          (X.formal word sign n π (κ 1 / X.denominator) (κ 2 / X.denominator)
            ![κ 0, κ 3, κ 4, κ 5, κ 6]) ∘ (complexifyCLM a) := by
        ext y'
        dsimp [AdditiveChargeData.terminal, Function.comp_def]
        rw [if_pos hP, complexifyCLM_apply]
      rw [h_eq]
      have hroom_y : complexify y ∈ X.room := hroom y hy
      have h_anC : AnalyticAt ℂ
          (X.formal word sign n π (κ 1 / X.denominator) (κ 2 / X.denominator)
            ![κ 0, κ 3, κ 4, κ 5, κ 6]) (complexify y) :=
        X.formal_analytic word sign n π (κ 1 / X.denominator) (κ 2 / X.denominator)
          ![κ 0, κ 3, κ 4, κ 5, κ 6] _ hroom_y
      have h_anR : AnalyticAt ℝ
          (X.formal word sign n π (κ 1 / X.denominator) (κ 2 / X.denominator)
            ![κ 0, κ 3, κ 4, κ 5, κ 6]) (complexify y) :=
        h_anC.restrictScalars
      rw [← complexifyCLM_apply a y] at h_anR
      exact h_anR.compContinuousLinearMap
    · have h_zero : X.terminal.large word sign n π κ = fun _ => 0 := by
        ext y'
        dsimp [AdditiveChargeData.terminal]
        rw [if_neg hP]
      rw [h_zero]
      exact analyticAt_const
  · intro word sign n π κ q hq y hy
    by_cases hP : π ∈ X.boundedPrefactors word sign n
    · have h_eq : (fun z : ℝ × Space a => X.terminal.bounded word sign n π κ z.1 z.2) =
          (fun p : ℂ × ComplexSpace a => X.boundedFormal word sign n π κ p.1 p.2) ∘ (boundedCLM a) := by
        ext z
        dsimp [AdditiveChargeData.terminal, Function.comp_def]
        rw [if_pos hP, boundedCLM_apply]
      rw [h_eq]
      have hq_room : (q : ℂ) ∈ additiveInnerRoom X.threshold X.angle sign :=
        real_mem_additiveInnerRoom X.threshold_large X.angle_positive (lt_of_lt_of_le hθ hq) sign
      have hy_room : complexify y ∈ X.room := hroom y hy
      have hp_mem : ((q : ℂ), complexify y) ∈ additiveInnerRoom X.threshold X.angle sign ×ˢ X.room :=
        ⟨hq_room, hy_room⟩
      have h_anC : AnalyticAt ℂ
          (fun p : ℂ × ComplexSpace a => X.boundedFormal word sign n π κ p.1 p.2) ((q : ℂ), complexify y) :=
        X.boundedFormal_analytic word sign n π κ _ hp_mem
      have h_anR : AnalyticAt ℝ
          (fun p : ℂ × ComplexSpace a => X.boundedFormal word sign n π κ p.1 p.2) ((q : ℂ), complexify y) :=
        h_anC.restrictScalars
      rw [← boundedCLM_apply a (q, y)] at h_anR
      exact h_anR.compContinuousLinearMap
    · have h_zero : (fun z : ℝ × Space a => X.terminal.bounded word sign n π κ z.1 z.2) = fun _ => 0 := by
        ext z
        dsimp [AdditiveChargeData.terminal]
        rw [if_neg hP]
      rw [h_zero]
      exact analyticAt_const

end Hilbert16.AdditiveB
