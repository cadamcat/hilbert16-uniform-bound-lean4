import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Admissibility of the terminal data of damped charge data -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

private theorem realComplexify_analyticAt (n : ℕ) (x : Space n) :
    AnalyticAt ℝ (@complexify n) x := by
  apply AnalyticAt.pi
  intro i
  exact (Complex.ofRealCLM.analyticAt _).comp
    ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt x)

/- Proof sketch. As `Hilbert16.AdditiveB.additiveB_chargeTerminal_admissible`
(AdditiveB/Pending/ChargeTerminalAdmissible.lean): the prefactor sets lie in the `Finset`s
`X.prefactors word sign n` and `X.boundedPrefactors word sign n` (definition
`AdditiveChargeData.terminal`); analyticity at `y ∈ additiveABoundedClosure C` from
`formal_analytic` / `boundedFormal_analytic` on the open room containing `complexify y` (`hroom`),
`AnalyticAt.restrictScalars`, composition with the continuous `ℝ`-linear `complexify`, and local
constancy of the `if` condition; `(q : ℂ) ∈ additiveInnerRoom` for real `q ≥ C.threshold`
by `hθ`. -/
/-- The terminal data of charge data of a damped certificate are admissible as soon as the
threshold of the data is below that of the certificate and the room of the data contains the
complexified closed bounded box. Source: `06-additive.tex:1173–1252`. -/
theorem additiveA_chargeTerminal_admissible {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (X : AdditiveChargeData K (.additiveA S C))
    (hθ : X.threshold < C.threshold)
    (hroom : ∀ y ∈ additiveABoundedClosure C, complexify y ∈ X.room) :
    X.terminal.Admissible C := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro word sign n
    refine (X.prefactors word sign n).finite_toSet.subset ?_
    intro π hπ
    rcases hπ with ⟨κ, hκ⟩
    by_contra hnot
    apply hκ
    ext y
    dsimp [AdditiveChargeData.terminal]
    split_ifs with h
    · exact (hnot h.1).elim
    · rfl
  · intro word sign n
    refine (X.boundedPrefactors word sign n).finite_toSet.subset ?_
    intro π hπ
    rcases hπ with ⟨κ, hκ⟩
    by_contra hnot
    apply hκ
    ext q y
    dsimp [AdditiveChargeData.terminal]
    split_ifs with h
    · exact (hnot h).elim
    · rfl
  · intro word sign n π κ y hy
    by_cases hcond : π ∈ X.prefactors word sign n ∧ X.denominator ∣ κ 1 ∧ X.denominator ∣ κ 2
    · have hmem : complexify y ∈ X.room := hroom y hy
      have han : AnalyticAt ℂ (X.formal word sign n π (κ 1 / X.denominator) (κ 2 / X.denominator)
          ![κ 0, κ 3, κ 4, κ 5, κ 6]) (complexify y) :=
        X.formal_analytic word sign n π (κ 1 / X.denominator) (κ 2 / X.denominator)
          ![κ 0, κ 3, κ 4, κ 5, κ 6] (complexify y) hmem
      have hcomp : AnalyticAt ℝ (fun y' : Space a =>
          X.formal word sign n π (κ 1 / X.denominator) (κ 2 / X.denominator)
            ![κ 0, κ 3, κ 4, κ 5, κ 6] (complexify y')) y := by
        simpa only [Function.comp_def] using
          (han.restrictScalars (𝕜 := ℝ)).comp (realComplexify_analyticAt a y)
      have heq : X.terminal.large word sign n π κ = fun y' : Space a =>
          X.formal word sign n π (κ 1 / X.denominator) (κ 2 / X.denominator)
            ![κ 0, κ 3, κ 4, κ 5, κ 6] (complexify y') := by
        ext y'
        dsimp [AdditiveChargeData.terminal]
        split_ifs with h
        · rfl
        · exact (h hcond).elim
      rw [heq]
      exact hcomp
    · have heq : X.terminal.large word sign n π κ = fun _ : Space a => (0 : ℂ) := by
        ext y'
        dsimp [AdditiveChargeData.terminal]
        split_ifs with h
        · exact (hcond h).elim
        · rfl
      rw [heq]
      exact analyticAt_const
  · intro word sign n π κ q hq y hy
    by_cases hcond : π ∈ X.boundedPrefactors word sign n
    · have hq_room : (q : ℂ) ∈ additiveInnerRoom X.threshold X.angle sign := by
        dsimp [additiveInnerRoom]
        have hq_pos : 0 < q := by linarith [X.threshold_large]
        have h_prod_pos : 0 < X.angle * q := mul_pos X.angle_positive hq_pos
        have h_neg : -(X.angle * q) < 0 := neg_lt_zero.mpr h_prod_pos
        refine ⟨by linarith, ?_⟩
        cases sign
        · dsimp; rw [neg_zero]; exact h_neg
        · dsimp; exact h_neg
      have hmem : ((q : ℂ), complexify y) ∈
          additiveInnerRoom X.threshold X.angle sign ×ˢ X.room :=
        ⟨hq_room, hroom y hy⟩
      have han : AnalyticAt ℂ
          (fun p : ℂ × ComplexSpace a => X.boundedFormal word sign n π κ p.1 p.2)
          ((q : ℂ), complexify y) :=
        X.boundedFormal_analytic word sign n π κ ((q : ℂ), complexify y) hmem
      have h1 : AnalyticAt ℝ (fun z : ℝ × Space a => (z.1 : ℂ)) (q, y) :=
        (Complex.ofRealCLM.analyticAt _).comp analyticAt_fst
      have h2 : AnalyticAt ℝ (fun z : ℝ × Space a => complexify z.2) (q, y) := by
        simpa only [Function.comp_def] using
          (realComplexify_analyticAt a y).comp analyticAt_snd
      have hpair : AnalyticAt ℝ (fun z : ℝ × Space a => ((z.1 : ℂ), complexify z.2)) (q, y) :=
        h1.prod h2
      have hcomp : AnalyticAt ℝ
          (fun z : ℝ × Space a => X.boundedFormal word sign n π κ (z.1 : ℂ) (complexify z.2))
          (q, y) := by
        simpa only [Function.comp_def] using
          AnalyticAt.comp
            (g := fun p : ℂ × ComplexSpace a => X.boundedFormal word sign n π κ p.1 p.2)
            (f := fun z : ℝ × Space a => ((z.1 : ℂ), complexify z.2))
            (x := (q, y))
            han.restrictScalars
            hpair
      have heq : (fun z : ℝ × Space a => X.terminal.bounded word sign n π κ z.1 z.2) =
          fun z : ℝ × Space a => X.boundedFormal word sign n π κ (z.1 : ℂ) (complexify z.2) := by
        ext z
        dsimp [AdditiveChargeData.terminal]
        split_ifs
        rfl
      rw [heq]
      exact hcomp
    · have heq : (fun z : ℝ × Space a => X.terminal.bounded word sign n π κ z.1 z.2) =
          fun _ : ℝ × Space a => (0 : ℂ) := by
        ext z
        dsimp [AdditiveChargeData.terminal]
        split_ifs
        rfl
      rw [heq]
      exact analyticAt_const

end Hilbert16.AdditiveA
