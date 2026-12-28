import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.Pending.LiteralChartRegular
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.MixRep
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.LetterPres
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.Pending.AddBKernel
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Residual additive letters: `addMismatch_regular`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

private theorem readArgC_analyticAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k r : ℕ} {x : X} {Y : X → Space (k + r)}
    (hY : AnalyticAt ℝ Y x) :
    AnalyticAt ℝ (fun z => readArgC (Y z)) x := by
  have hcoord (j : Fin (k + r)) : AnalyticAt ℝ (fun z => Y z j) x :=
    (analyticAt_pi_iff.mp hY) j
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) m
    · simp only [readArgC, mkArg, complexify, Fin.append_left]
      exact (Complex.ofRealCLM.analyticAt _).comp (hcoord (Fin.castAdd r j))
    · simp only [readArgC, mkArg, complexify, Fin.append_left, Fin.append_right]
      exact (Complex.ofRealCLM.analyticAt _).comp (hcoord (Fin.natAdd k j))
  · have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    simp only [readArgC, mkArg, complexify, Fin.append_right]
    exact analyticAt_const

private theorem readArgC_mem_baseBoxC {k r : ℕ} {ω₀ : Space k} {ρ : ℝ}
    {y : Space (k + r)} (hy : y ∈ ball (readCenter ω₀) ρ) :
    readArgC y ∈ baseBoxC (complexify ω₀) ρ := by
  have hnorm : ‖y - readCenter ω₀‖ < ρ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  let O : Space k := fun l => y (Fin.castAdd r l)
  let X : Space r := fun j => y (Fin.natAdd k j)
  have hOle : ‖O - ω₀‖ ≤ ‖y - readCenter ω₀‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => ?_
    have hcoord := norm_le_pi_norm (y - readCenter ω₀) (Fin.castAdd r l)
    simpa [O, readCenter, Fin.append_left, Pi.sub_apply] using hcoord
  have hXle : ‖X‖ ≤ ‖y - readCenter ω₀‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    have hcoord := norm_le_pi_norm (y - readCenter ω₀) (Fin.natAdd k j)
    simpa [X, readCenter, Fin.append_right, Pi.sub_apply] using hcoord
  have hO : ‖O - ω₀‖ < ρ := hOle.trans_lt hnorm
  have hX : ‖X‖ < ρ := hXle.trans_lt hnorm
  have hOrd : argOrdC (readArgC y) = complexify O := by
    funext l
    simp [readArgC, mkArg, argOrdC, O, complexify, Fin.append_left, Fin.append_right]
  have hProf : argProfC (readArgC y) = complexify X := by
    funext j
    simp [readArgC, mkArg, argProfC, X, complexify, Fin.append_left, Fin.append_right]
  change ‖argOrdC (readArgC y) - complexify ω₀‖ < ρ ∧
    ‖argProfC (readArgC y)‖ < ρ
  refine ⟨?_, ?_⟩
  · rw [hOrd]
    have hsub : complexify O - complexify ω₀ = complexify (O - ω₀) := by
      funext l
      simp [complexify]
    rw [hsub, Hilbert16.TerminalAnnuli.norm_complexify]
    exact hO
  · rw [hProf, Hilbert16.TerminalAnnuli.norm_complexify]
    exact hX

private theorem zeroProfA_analyticAt {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    AnalyticAt ℂ (zeroProfA : ComplexSpace (k + r + 1) → ComplexSpace (k + r + 1)) w := by
  have hproj (i : Fin (k + r + 1)) :
      AnalyticAt ℂ (fun z : ComplexSpace (k + r + 1) => z i) w :=
    (ContinuousLinearMap.proj (R := ℂ) i).analyticAt w
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [zeroProfA, mkArgC, Fin.append_left, argOrdC]
      exact hproj (Fin.castAdd 1 (Fin.castAdd r l))
    · simp only [zeroProfA, mkArgC, Fin.append_left, Fin.append_right, argProfC]
      exact analyticAt_const
  · have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    simp only [zeroProfA, mkArgC, Fin.append_right]
    exact hproj (Fin.last _)

set_option maxHeartbeats 1000000 in
private theorem residualReadBundleAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) {x : X}
    (hρ₁ : 0 < ρ₁)
    (Y : X → Space (N.factor.ordinaryCount + N.profiles.count))
    (hY : AnalyticAt ℝ Y x)
    (hball : Y x ∈ ball (readCenter ω₀) ρ₁) :
    0 < Rd.actRe (Y x) ∧
      AnalyticAt ℝ (fun z => Rd.actRe (Y z)) x ∧
      AnalyticAt ℝ (fun z => Rd.restRe (Y z)) x ∧
      AnalyticAt ℝ (fun z => Rd.logActRe (Y z)) x ∧
      ∀ c : ℚ, AnalyticAt ℝ (fun z => Rd.shPowRe c (Y z)) x := by
  have hargA : AnalyticAt ℝ (fun z => readArgC (Y z)) x := readArgC_analyticAt hY
  have hargbox : readArgC (Y x) ∈ baseBoxC (complexify ω₀) ρ₁ :=
    readArgC_mem_baseBoxC hball
  have hzeroBox : zeroProfA (readArgC (Y x)) ∈ baseBoxC (complexify ω₀) ρ₁ :=
    zeroProfA_mem hρ₁ hargbox
  have hzeroA : AnalyticAt ℝ
      (fun z => zeroProfA (readArgC (Y z))) x :=
    AnalyticAt.comp (g := fun w : ComplexSpace
        (N.factor.ordinaryCount + N.profiles.count + 1) => zeroProfA w)
      (f := fun z => readArgC (Y z))
      (zeroProfA_analyticAt (readArgC (Y x))).restrictScalars hargA
  have hpotA : AnalyticAt ℝ
      (fun z => Rd.pot (zeroProfA (readArgC (Y z)))) x :=
    AnalyticAt.comp (g := Rd.pot) (f := fun z => zeroProfA (readArgC (Y z)))
      (Rd.pot_analytic _ hzeroBox).restrictScalars hzeroA
  have hshiftA : AnalyticAt ℝ (fun z => Rd.shift (readArgC (Y z))) x :=
    AnalyticAt.comp (g := Rd.shift) (f := fun z => readArgC (Y z))
      (Rd.shift_analytic _ hargbox).restrictScalars hargA
  have hrestA : AnalyticAt ℝ (fun z => Rd.rest (readArgC (Y z))) x :=
    AnalyticAt.comp (g := Rd.rest) (f := fun z => readArgC (Y z))
      (Rd.rest_analytic _ hargbox).restrictScalars hargA
  have hbaseEq := Rd.base_eq (readArgC (Y x)) hargbox
  have hpotNear : ‖Rd.pot (zeroProfA (readArgC (Y x))) - 1‖ ≤ 1 / 2 := by
    rw [hbaseEq]
    exact Rd.diag_near _ hzeroBox
  have hpotReLower : 1 / 2 ≤ (Rd.pot (zeroProfA (readArgC (Y x)))).re := by
    have hle := (Complex.abs_re_le_norm
      (Rd.pot (zeroProfA (readArgC (Y x))) - 1)).trans hpotNear
    rw [Complex.sub_re, Complex.one_re] at hle
    have habs := abs_le.mp hle
    linarith
  have hshiftNear : ‖Rd.shift (readArgC (Y x)) - 1‖ ≤ 1 / 2 :=
    Rd.shift_near _ hargbox
  have hshiftReLower : 1 / 2 ≤ (Rd.shift (readArgC (Y x))).re := by
    have hle := (Complex.abs_re_le_norm (Rd.shift (readArgC (Y x)) - 1)).trans hshiftNear
    rw [Complex.sub_re, Complex.one_re] at hle
    have habs := abs_le.mp hle
    linarith
  have hActPos : 0 < Rd.actRe (Y x) := by
    unfold AnnularResidual.actRe
    exact mul_pos (lt_of_lt_of_le (by norm_num) hpotReLower)
      (lt_of_lt_of_le (by norm_num) hshiftReLower)
  have hActA : AnalyticAt ℝ (fun z => Rd.actRe (Y z)) x := by
    unfold AnnularResidual.actRe
    exact ((Complex.reCLM.analyticAt _).comp hpotA).mul
      ((Complex.reCLM.analyticAt _).comp hshiftA)
  have hRestA : AnalyticAt ℝ (fun z => Rd.restRe (Y z)) x := by
    unfold AnnularResidual.restRe
    exact (Complex.reCLM.analyticAt _).comp hrestA
  have hLogA : AnalyticAt ℝ (fun z => Rd.logActRe (Y z)) x := by
    unfold AnnularResidual.logActRe
    exact AnalyticAt.comp (g := Real.log) (f := fun z => Rd.actRe (Y z))
      (analyticAt_log hActPos) hActA
  have hPowA (c : ℚ) : AnalyticAt ℝ (fun z => Rd.shPowRe c (Y z)) x := by
    have hshiftPos : 0 < (Rd.shift (readArgC (Y x))).re :=
      lt_of_lt_of_le (by norm_num) hshiftReLower
    have hpowC : AnalyticAt ℂ
        (fun z : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) =>
          Rd.shift z ^ (c : ℂ)) (readArgC (Y x)) :=
      (Rd.shift_analytic _ hargbox).cpow analyticAt_const (Or.inl hshiftPos)
    have hpowA' : AnalyticAt ℝ
        (fun z => Rd.shift (readArgC (Y z)) ^ (c : ℂ)) x :=
      AnalyticAt.comp (g := fun w : ComplexSpace
          (N.factor.ordinaryCount + N.profiles.count + 1) => Rd.shift w ^ (c : ℂ))
        (f := fun z => readArgC (Y z)) hpowC.restrictScalars hargA
    unfold AnnularResidual.shPowRe
    exact (Complex.reCLM.analyticAt _).comp hpowA'
  exact ⟨hActPos, hActA, hRestA, hLogA, hPowA⟩

set_option maxHeartbeats 1000000 in
private theorem addKargsE_analyticAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (hρ₁ : 0 < ρ₁)
    (κ : ℝ) (D : ℕ) (rev : Bool)
    {x : X} (B : X → ℝ) (Cf : X → Space N.profiles.count)
    (O : X → Space N.factor.ordinaryCount) (lq lp lvL lvR : X → ℝ)
    (hB : AnalyticAt ℝ B x) (hCf : ∀ k, AnalyticAt ℝ (fun y => Cf y k) x)
    (hO : ∀ k, AnalyticAt ℝ (fun y => O y k) x)
    (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x)
    (hlvL : AnalyticAt ℝ lvL x) (hlvR : AnalyticAt ℝ lvR x)
    (hreadq : readIn N (O x) (Cf x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hreadp : readIn N (O x) (Cf x) (lp x) ∈ ball (readCenter ω₀) ρ₁)
    (hκB : 0 < κ * B x) (hD : 0 < D)
    (hratio : 0 < Rd.ratioE κ D (B x) (Cf x) (O x) (lq x) (lp x)) :
    AnalyticAt ℝ (fun y => Rd.kargsE κ D rev (B y) (Cf y) (O y)
      (lq y) (lp y) (lvL y) (lvR y)) x ∧
    AnalyticAt ℝ (fun y => Rd.dQE κ D (B y) (Cf y) (O y) (lq y) (lp y)) x := by
  have hreadqA : AnalyticAt ℝ (fun y => readIn N (O y) (Cf y) (lq y)) x := by
    refine AnalyticAt.pi fun idx => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) idx
    · simp only [readIn, Fin.append_left]
      exact hO k
    · simp only [readIn, Fin.append_right, pureY]
      split_ifs
      · exact (hCf k).mul (analyticAt_rexp.comp (analyticAt_const.mul hlq))
      · exact analyticAt_const
  have hreadpA : AnalyticAt ℝ (fun y => readIn N (O y) (Cf y) (lp y)) x := by
    refine AnalyticAt.pi fun idx => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) idx
    · simp only [readIn, Fin.append_left]
      exact hO k
    · simp only [readIn, Fin.append_right, pureY]
      split_ifs
      · exact (hCf k).mul (analyticAt_rexp.comp (analyticAt_const.mul hlp))
      · exact analyticAt_const
  have hreadqBundle := residualReadBundleAt Rd hρ₁
    (fun y => readIn N (O y) (Cf y) (lq y)) hreadqA hreadq
  have hreadpBundle := residualReadBundleAt Rd hρ₁
    (fun y => readIn N (O y) (Cf y) (lp y)) hreadpA hreadp
  have hactReQ := hreadqBundle.2.1
  have hactReP := hreadpBundle.2.1
  have hrestReQ := hreadqBundle.2.2.1
  have hlogActQ := hreadqBundle.2.2.2.1
  have hlogActP := hreadpBundle.2.2.2.1
  have hshPowQ (k : Fin N.profiles.count) := hreadqBundle.2.2.2.2 (N.profiles.clockPower k)
  have hshPowP (k : Fin N.profiles.count) := hreadpBundle.2.2.2.2 (N.profiles.clockPower k)
  have hactReQpos : 0 < Rd.actRe (readIn N (O x) (Cf x) (lq x)) := hreadqBundle.1
  have hactRePpos : 0 < Rd.actRe (readIn N (O x) (Cf x) (lp x)) := hreadpBundle.1
  have hκConst : AnalyticAt ℝ (fun _ : X => κ) x := analyticAt_const
  have hactQpos : 0 < Rd.actE κ (B x) (Cf x) (O x) (lq x) := by
    unfold AnnularResidual.actE
    positivity
  have hactPpos : 0 < Rd.actE κ (B x) (Cf x) (O x) (lp x) := by
    unfold AnnularResidual.actE
    positivity
  have hactQ : AnalyticAt ℝ (fun y => Rd.actE κ (B y) (Cf y) (O y) (lq y)) x := by
    unfold AnnularResidual.actE
    exact ((hκConst.mul hB).mul (analyticAt_rexp.comp hlq)).mul hactReQ
  have hactP : AnalyticAt ℝ (fun y => Rd.actE κ (B y) (Cf y) (O y) (lp y)) x := by
    unfold AnnularResidual.actE
    exact ((hκConst.mul hB).mul (analyticAt_rexp.comp hlp)).mul hactReP
  have hgamQ : AnalyticAt ℝ (fun y => Rd.gamE κ (B y) (Cf y) (O y) (lq y)) x := by
    unfold AnnularResidual.gamE
    exact ((hκConst.mul hB).mul (analyticAt_rexp.comp hlq)).mul hrestReQ
  have houter : AnalyticAt ℝ
      (fun y => Rd.outerE κ D (B y) (Cf y) (O y) (lq y) (lp y)) x := by
    unfold AnnularResidual.outerE
    exact (hactP.div_const (c := (D : ℝ))).add ((hgamQ.div_const (c := (D : ℝ))).mul
      ((hlp.sub hlq).add (hlogActP.sub hlogActQ)))
  have hdQ : AnalyticAt ℝ
      (fun y => Rd.dQE κ D (B y) (Cf y) (O y) (lq y) (lp y)) x := by
    unfold AnnularResidual.dQE
    exact houter.sub (hactQ.div_const (c := (D : ℝ)))
  have hdelta : AnalyticAt ℝ (fun y => Rd.deltaE (Cf y) (O y) (lq y)) x := by
    unfold AnnularResidual.deltaE
    exact hrestReQ.div hactReQ (ne_of_gt hactReQpos)
  have hratioA : AnalyticAt ℝ
      (fun y => Rd.ratioE κ D (B y) (Cf y) (O y) (lq y) (lp y)) x := by
    unfold AnnularResidual.ratioE
    have hden : 0 < Rd.actE κ (B x) (Cf x) (O x) (lp x) / D := by
      exact div_pos hactPpos (by exact_mod_cast hD)
    exact houter.div (hactP.div_const (c := (D : ℝ))) hden.ne'
  have hpow (k : Fin N.profiles.count) : AnalyticAt ℝ
      (fun y => Rd.powE κ D (B y) (Cf y) (O y) (lq y) (lp y) k) x := by
    unfold AnnularResidual.powE
    exact AnalyticAt.comp (g := fun u => Real.rpow u (N.profiles.clockPower k : ℝ))
      (f := fun y => Rd.ratioE κ D (B y) (Cf y) (O y) (lq y) (lp y))
      (rpow_analyticAt_of_pos hratio (N.profiles.clockPower k : ℝ)) hratioA
  have hslotQ (k : Fin N.profiles.count) : AnalyticAt ℝ
      (fun y => Rd.slotE (Cf y) (O y) (lq y) (lvL y) k) x := by
    unfold AnnularResidual.slotE
    exact ((hCf k).mul (analyticAt_rexp.comp
      ((analyticAt_const.mul hlq).add (analyticAt_const.mul hlvL)))).mul (hshPowQ k)
  have hslotP (k : Fin N.profiles.count) : AnalyticAt ℝ
      (fun y => Rd.slotE (Cf y) (O y) (lp y) (lvL y) k) x := by
    unfold AnnularResidual.slotE
    exact ((hCf k).mul (analyticAt_rexp.comp
      ((analyticAt_const.mul hlp).add (analyticAt_const.mul hlvL)))).mul (hshPowP k)
  have hslow : AnalyticAt ℝ
      (fun y => Rd.slowE κ D (B y) (Cf y) (O y) (lq y) (lp y) (lvL y)) x := by
    unfold AnnularResidual.slowE
    refine AnalyticAt.pi fun idx => ?_
    refine Fin.lastCases ?_ (fun k => ?_) idx
    · simp only [Fin.snoc_last]
      exact hdelta
    · simp only [Fin.snoc_castSucc]
      split_ifs with hstate hclock
      · exact hslotQ k
      · exact (hslotP k).mul (hpow k)
      · exact analyticAt_const
  have hleft : AnalyticAt ℝ
      (fun y => Rd.leftE κ D rev (B y) (Cf y) (O y) (lq y) (lp y) (lvL y)) x := by
    unfold AnnularResidual.leftE
    refine AnalyticAt.pi fun k => ?_
    by_cases hside : leftSide κ N.profiles.statePower k
    · simp only [if_pos hside]
      have hcoeff : AnalyticAt ℝ
          (fun _ : X => (if rev then -(κ * D) else 0) *
            (N.profiles.statePower k : ℝ)) x := analyticAt_const
      exact (hslotQ k).mul (analyticAt_rexp.comp (hcoeff.mul hdQ))
    · simp only [if_neg hside]
      exact analyticAt_const
  have hright : AnalyticAt ℝ
      (fun y => Rd.rightE κ D rev (B y) (Cf y) (O y) (lq y) (lp y) (lvL y)) x := by
    unfold AnnularResidual.rightE
    refine AnalyticAt.pi fun k => ?_
    by_cases hside : rightSide κ N.profiles.statePower k
    · simp only [if_pos hside]
      have hcoeff : AnalyticAt ℝ
          (fun _ : X => (if rev then 0 else κ * D) *
            (N.profiles.statePower k : ℝ)) x := analyticAt_const
      exact ((hslotP k).mul (analyticAt_rexp.comp (hcoeff.mul hdQ))).mul (hpow k)
    · simp only [if_neg hside]
      exact analyticAt_const
  have hinput : AnalyticAt ℝ
      (fun y => Rd.inputE κ D rev (B y) (Cf y) (O y) (lq y) (lp y) (lvL y) (lvR y)) x := by
    unfold AnnularResidual.inputE
    cases rev
    · simp only [Bool.false_eq_true, ite_false]
      exact analyticAt_const
    · simp only [ite_true]
      have hcoeff : AnalyticAt ℝ (fun _ : X => κ * D) x := analyticAt_const
      exact (hlvR.sub hlvL).add (hcoeff.mul hdQ)
  refine ⟨?_, hdQ⟩
  unfold AnnularResidual.kargsE
  refine ((additiveLayout (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount).symm.toContinuousLinearMap.analyticAt _).comp ?_
  exact (hactQ.div_const (c := (D : ℝ))).prod (houter.prod (hdelta.prod
    (hslow.prod (hleft.prod (hright.prod (hinput.prod (AnalyticAt.pi hO)))))))

set_option maxHeartbeats 1000000 in
private theorem withStateB_analyticAt (S : AdditiveBSpec) (x₀ : Space (bDim S)) {x : ℝ} :
    AnalyticAt ℝ (fun y => withStateB S x₀ y) x := by
  unfold withStateB
  refine ((additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension).symm.toContinuousLinearMap.analyticAt _).comp ?_
  exact analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod
    (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod
      (analyticAt_id.prod analyticAt_const))))))

private theorem withStateB_atState (S : AdditiveBSpec) (x : Space (bDim S)) :
    withStateB S x (layState S.slow.count S.left.count S.right.count S.ordinaryDimension x) = x := by
  let L := additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension
  unfold withStateB
  have hargs :
      (layClock S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layOuter S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layAction S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        laySlow S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layLeft S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layRight S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layState S.slow.count S.left.count S.right.count S.ordinaryDimension x,
        layParam S.slow.count S.left.count S.right.count S.ordinaryDimension x) = L x := by
    rfl
  rw [hargs]
  exact L.symm_apply_apply x

set_option maxHeartbeats 4000000 in
private theorem kargsE_withStateB (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    (hρ₁ : 0 < ρ₁) (hρ₃ : 0 < ρ₃) (κ : ℝ) (D : ℕ) (rev : Bool)
    (B : ℝ) (Cf : Space N.profiles.count) (O : Space N.factor.ordinaryCount)
    (lq lp lvL lvR lvR' : ℝ) :
    Rd.kargsE κ D rev B Cf O lq lp lvL lvR =
      withStateB (residualSpec Rd hρ₁ hρ₃ N.profiles.nonconstant κ D)
        (Rd.kargsE κ D rev B Cf O lq lp lvL lvR')
        (Rd.inputE κ D rev B Cf O lq lp lvL lvR) := by
  dsimp [residualSpec, residSlow, residCharges, bDim] at ⊢
  unfold AnnularResidual.kargsE withStateB
  change (additiveLayout (N.profiles.count + 1) N.profiles.count N.profiles.count
    N.factor.ordinaryCount).symm _ =
    (additiveLayout (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount).symm _
  apply congrArg (additiveLayout (N.profiles.count + 1) N.profiles.count N.profiles.count
    N.factor.ordinaryCount).symm
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
    (Prod.ext ?_ (Prod.ext ?_ ?_))))))
  · simp [← additiveLayout_clock, ContinuousLinearEquiv.apply_symm_apply]
  · simp [← additiveLayout_outer, ContinuousLinearEquiv.apply_symm_apply]
  · simp [← additiveLayout_action, ContinuousLinearEquiv.apply_symm_apply]
  · ext j
    simp [← additiveLayout_slow, ContinuousLinearEquiv.apply_symm_apply]
  · ext j
    simp [← additiveLayout_left, ContinuousLinearEquiv.apply_symm_apply]
  · ext j
    simp [← additiveLayout_right, ContinuousLinearEquiv.apply_symm_apply]
  · simp [AnnularResidual.inputE, ← additiveLayout_state,
      ContinuousLinearEquiv.apply_symm_apply]
  · ext j
    simp [← additiveLayout_param, ContinuousLinearEquiv.apply_symm_apply]

set_option maxHeartbeats 12000000 in
/- Proof sketch. Fix the left endpoint and factor the mismatch through the right chart's clock and
state coordinates. Chart regularity supplies a direction that fixes the clock and changes the
state. In the forward orientation the kernel arguments are independent of the right state, so the
state partial derivative is `1 / u`. In the reversed orientation the state enters only the kernel
input, whose derivative is nonzero by hypothesis; the mismatch partial is that derivative times
`-(1 / u)`. The residual readings and kernel transfer make the mismatch analytic near the base
point, so a nonzero state partial gives a nonzero derivative in the physical endpoint. -/
/-- The mismatch of a residual additive letter, as a function of the proposed
right endpoint, has nonzero derivative at the finish of an actual subarc with
admitted base point. -/
theorem AnnularResidual.addMismatch_regular (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (hρ₁ : 0 < ρ₁)
    (hρ₃ : 0 < ρ₃) (κ : ℝ) {D : ℕ} (hD : 0 < D) (rev : Bool) (Cw : ℝ)
    (K : Rd.AddK hρ₁ hρ₃ κ (D := D))
    (hderiv : ∀ x ∈ K.domain,
      deriv (fun y => K.transfer
        (withStateB (residualSpec Rd hρ₁ hρ₃ N.profiles.nonconstant κ D) x y))
        (layState (N.profiles.count + 1) N.profiles.count N.profiles.count
          N.factor.ordinaryCount x) ≠ 0)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ScalarSubarc P V curve start finish)
    (hb : Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      Rd.addBase L0 i j κ D rev Cw K.domain) :
    fderiv ℝ (fun z => Rd.addMismatch L0 i j hρ₁ hρ₃ κ rev K
      (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) z))) (curve finish) ≠ 0 := by
  have hV := h.degree
  set eL := curve start
  set z₀ := curve finish
  have hfin : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region :=
    h.admissible finish (right_mem_Icc.mpr h.ordered.le)
  have hpre : Fin.append (annLetterParam L0 N V) (endpointPair eL z₀) ∈
      LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j :=
    hb.1.1.1
  have hch := (chartSet_ann_iff L0 N V i j eL z₀).mp hpre.1
  obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ :=
    literal_chart_regular L0 V hV j z₀ hfin hch.2
  set Θ : Plane → ℝ := fun z => L0.slot j (L0.clockSlot j)
    (Fin.append (L0.param V) (planeCoordinates z)) with hΘdef
  set Υ : Plane → ℝ := fun z => L0.slot j (L0.stateSlot j)
    (Fin.append (L0.param V) (planeCoordinates z)) with hΥdef
  set xl := Fin.append (annLetterParam L0 N V) (endpointPair eL z₀) with hxl
  set Bv := rdB L0 N.profiles.count N.factor.ordinaryCount xl with hBv
  set Cv := rdC L0 N.profiles.count N.factor.ordinaryCount xl with hCv
  set Ov := rdO L0 N.profiles.count N.factor.ordinaryCount xl with hOv
  set lgL₀ := LongLetterData.lgL L0 i xl with hlgL₀
  set lvL₀ := LongLetterData.lvL L0 i xl with hlvL₀
  have hconst : ∀ z : Plane,
      rdB L0 N.profiles.count N.factor.ordinaryCount
        (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = Bv ∧
      rdC L0 N.profiles.count N.factor.ordinaryCount
        (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = Cv ∧
      rdO L0 N.profiles.count N.factor.ordinaryCount
        (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = Ov ∧
      LongLetterData.lgL L0 i
        (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = lgL₀ ∧
      LongLetterData.lvL L0 i
        (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = lvL₀ ∧
      rdClockR L0 N.profiles.count N.factor.ordinaryCount j
        (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = Θ z ∧
      rdStateR L0 N.profiles.count N.factor.ordinaryCount j
        (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = Υ z := by
    intro z
    refine ⟨by simp [hBv, hxl], by simp [hCv, hxl], by simp [hOv, hxl], ?_, ?_, ?_, ?_⟩
    · simp only [hlgL₀, LongLetterData.lgL, rdClockL, tgBI, hxl, chL_ann]
    · simp only [hlvL₀, LongLetterData.lvL, rdStateL, tgBI, hxl, chL_ann]
    · simp only [rdClockR, tgBJ, chR_ann, hΘdef, hxl]; rfl
    · simp only [rdStateR, tgBJ, chR_ann, hΥdef, hxl]; rfl
  have hτR : 0 < Θ z₀ := by
    have hh := hpre.2.2.2.1
    change 0 < rdClockR L0 N.profiles.count N.factor.ordinaryCount j xl at hh
    rw [(hconst z₀).2.2.2.2.2.1] at hh
    exact hh
  have hυR : 0 < Υ z₀ := by
    have hh := hpre.2.2.2.2
    change 0 < rdStateR L0 N.profiles.count N.factor.ordinaryCount j xl at hh
    rw [(hconst z₀).2.2.2.2.2.2] at hh
    exact hh
  set τ₀ := Θ z₀
  set υ₀ := Υ z₀
  set lq : ℝ × ℝ → ℝ := fun v => if rev then Real.log v.1 else lgL₀
  set lp : ℝ × ℝ → ℝ := fun v => if rev then lgL₀ else Real.log v.1
  set lvL : ℝ × ℝ → ℝ := fun _ => lvL₀
  set lvR : ℝ × ℝ → ℝ := fun v => Real.log v.2
  set lvR₀ := lvR (τ₀, υ₀)
  set F : ℝ × ℝ → ℝ := fun v =>
    Rd.outputE κ D rev Bv Cv Ov (lq v) (lp v) (lvL v) (lvR v) -
      K.transfer (Rd.kargsE κ D rev Bv Cv Ov (lq v) (lp v) (lvL v) (lvR v))
  have hfun : (fun z => Rd.addMismatch L0 i j hρ₁ hρ₃ κ rev K
      (Fin.append (annLetterParam L0 N V) (endpointPair eL z))) =
      fun z => F (Θ z, Υ z) := by
    funext z
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hconst z
    simp only [AnnularResidual.addMismatch, AnnularResidual.addOutput,
      AnnularResidual.addKargs, lgIn, lgOut, h1, h2, h3, h4, h5,
      LongLetterData.lgR, LongLetterData.lvR, h6, h7, F, lq, lp, lvL, lvR]
  have hhalf : ρ₁ / 2 < ρ₁ := by linarith
  have hreadL : readIn N Ov Cv lgL₀ ∈ ball (readCenter ω₀) ρ₁ := by
    have hh := Metric.ball_subset_ball hhalf.le hb.1.1.2.1
    simpa [hCv, hOv, hlgL₀, hxl, LongLetterData.lgL, rdClockL] using hh
  have hRClock := (hconst z₀).2.2.2.2.2.1
  have hRState := (hconst z₀).2.2.2.2.2.2
  have hLClock := (hconst z₀).2.2.2.1
  have hLState := (hconst z₀).2.2.2.2.1
  have hreadR : readIn N Ov Cv (Real.log (Θ z₀)) ∈ ball (readCenter ω₀) ρ₁ := by
    have hh := Metric.ball_subset_ball hhalf.le hb.1.1.2.2.1
    simpa [hCv, hOv, hxl, LongLetterData.lgR, hRClock] using hh
  have hlogτ : AnalyticAt ℝ (fun v : ℝ × ℝ => Real.log v.1) (τ₀, υ₀) := by
    exact AnalyticAt.comp (g := Real.log) (f := fun v : ℝ × ℝ => v.1)
      (analyticAt_log hτR) analyticAt_fst
  have hlogυ : AnalyticAt ℝ (fun v : ℝ × ℝ => Real.log v.2) (τ₀, υ₀) := by
    exact AnalyticAt.comp (g := Real.log) (f := fun v : ℝ × ℝ => v.2)
      (analyticAt_log hυR) analyticAt_snd
  have hlqA : AnalyticAt ℝ lq (τ₀, υ₀) := by
    cases rev
    · simpa [lq] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ => lgL₀) (τ₀, υ₀))
    · simpa [lq] using hlogτ
  have hlpA : AnalyticAt ℝ lp (τ₀, υ₀) := by
    cases rev
    · simpa [lp] using hlogτ
    · simpa [lp] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ => lgL₀) (τ₀, υ₀))
  have hlvLA : AnalyticAt ℝ lvL (τ₀, υ₀) := by
    simpa [lvL] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ => lvL₀) (τ₀, υ₀))
  have hlvRA : AnalyticAt ℝ lvR (τ₀, υ₀) := by
    simpa [lvR] using hlogυ
  have hreadq : readIn N Ov Cv (lq (τ₀, υ₀)) ∈ ball (readCenter ω₀) ρ₁ := by
    cases rev
    · simpa [lq] using hreadL
    · simpa [lq, τ₀] using hreadR
  have hreadp : readIn N Ov Cv (lp (τ₀, υ₀)) ∈ ball (readCenter ω₀) ρ₁ := by
    cases rev
    · simpa [lp, τ₀] using hreadR
    · simpa [lp] using hreadL
  have hκB : 0 < κ * Bv := by
    simpa [hBv, hxl] using hb.1.1.2.2.2
  have hratioEst :
      |Rd.ratioE κ D Bv Cv Ov (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) - 1| < 1 / 2 := by
    have hh := hb.1.2.2.2.2
    cases rev <;>
      simpa [hBv, hCv, hOv, hxl, lgIn, lgOut, LongLetterData.lgL, LongLetterData.lgR,
        lq, lp, τ₀, υ₀, hlgL₀, hLClock, hRClock] using hh
  have hratio : 0 < Rd.ratioE κ D Bv Cv Ov (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) := by
    have hlo := (abs_lt.mp hratioEst).1
    linarith
  have hKinfo :
      AnalyticAt ℝ (fun v : ℝ × ℝ => Rd.kargsE κ D rev Bv Cv Ov
        (lq v) (lp v) (lvL v) (lvR v)) (τ₀, υ₀) ∧
      AnalyticAt ℝ (fun v : ℝ × ℝ => Rd.dQE κ D Bv Cv Ov (lq v) (lp v)) (τ₀, υ₀) := by
    simpa [lq, lp, lvL, lvR] using
      (addKargsE_analyticAt Rd hρ₁ κ D rev
        (fun _ : ℝ × ℝ => Bv) (fun _ => Cv) (fun _ => Ov) lq lp lvL lvR
        analyticAt_const (fun _ => analyticAt_const) (fun _ => analyticAt_const)
        hlqA hlpA hlvLA hlvRA hreadq hreadp hκB hD hratio)
  have hκD : AnalyticAt ℝ (fun _ : ℝ × ℝ => κ * D) (τ₀, υ₀) := analyticAt_const
  have houtputA : AnalyticAt ℝ
      (fun v : ℝ × ℝ => Rd.outputE κ D rev Bv Cv Ov
        (lq v) (lp v) (lvL v) (lvR v)) (τ₀, υ₀) := by
    cases rev
    · have hA : AnalyticAt ℝ
          ((fun v : ℝ × ℝ => Real.log v.2) - (fun _ => lvL₀) -
            (fun _ => κ * D) *
              (fun v : ℝ × ℝ => Rd.dQE κ D Bv Cv Ov (lq v) (lp v))) (τ₀, υ₀) :=
        (hlogυ.sub analyticAt_const).sub (hκD.mul hKinfo.2)
      have heq : (fun v : ℝ × ℝ => Rd.outputE κ D false Bv Cv Ov
          (lq v) (lp v) (lvL v) (lvR v)) =
          ((fun v : ℝ × ℝ => Real.log v.2) - (fun _ => lvL₀) -
            (fun _ => κ * D) *
              (fun v : ℝ × ℝ => Rd.dQE κ D Bv Cv Ov (lq v) (lp v))) := by
        funext v
        simp [AnnularResidual.outputE, lq, lp, lvL, lvR]
      rw [heq]
      exact hA
    · simpa [AnnularResidual.outputE, lq, lp, lvL, lvR] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) (τ₀, υ₀))
  set X0 := Rd.kargsE κ D rev Bv Cv Ov (lq (τ₀, υ₀)) (lp (τ₀, υ₀))
    (lvL (τ₀, υ₀)) (lvR (τ₀, υ₀))
  have hKbase : Rd.addKargs L0 i j κ D rev xl = X0 := by
    simp [X0, AnnularResidual.addKargs, hBv, hCv, hOv, hxl, lgIn, lgOut,
      LongLetterData.lgL, LongLetterData.lgR, LongLetterData.lvL, LongLetterData.lvR,
      lq, lp, lvL, lvR, τ₀, υ₀, hlgL₀, hlvL₀, hLClock, hLState, hRClock, hRState]
  have hXdom : X0 ∈ K.domain := by
    have hh := hb.2
    change Rd.addKargs L0 i j κ D rev xl ∈ K.domain at hh
    rw [hKbase] at hh
    exact hh
  have hKargBase : Rd.kargsE κ D rev Bv Cv Ov
      (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) (lvL (τ₀, υ₀)) (lvR (τ₀, υ₀)) = X0 := rfl
  have hKtransfer : AnalyticAt ℝ K.transfer X0 := K.transfer_analytic X0 hXdom
  have hTK : AnalyticAt ℝ (fun v : ℝ × ℝ => K.transfer (Rd.kargsE κ D rev Bv Cv Ov
      (lq v) (lp v) (lvL v) (lvR v))) (τ₀, υ₀) := by
    have hKtransferAtBase : AnalyticAt ℝ K.transfer
        (Rd.kargsE κ D rev Bv Cv Ov
          (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) (lvL (τ₀, υ₀)) (lvR (τ₀, υ₀))) := by
      simpa [hKargBase] using hKtransfer
    exact AnalyticAt.comp (g := K.transfer)
      (f := fun v : ℝ × ℝ => Rd.kargsE κ D rev Bv Cv Ov
        (lq v) (lp v) (lvL v) (lvR v)) hKtransferAtBase hKinfo.1
  have hFan : AnalyticAt ℝ F (τ₀, υ₀) := by
    have heq : F =
        (fun v : ℝ × ℝ => Rd.outputE κ D rev Bv Cv Ov
          (lq v) (lp v) (lvL v) (lvR v)) -
          (fun v => K.transfer (Rd.kargsE κ D rev Bv Cv Ov
            (lq v) (lp v) (lvL v) (lvR v)) ) := by
      funext v
      rfl
    rw [heq]
    exact houtputA.sub hTK
  have hstate : layState (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount X0 = Rd.inputE κ D rev Bv Cv Ov
        (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) (lvL (τ₀, υ₀)) (lvR (τ₀, υ₀)) := by
    rw [← additiveLayout_state]
    simp [X0, AnnularResidual.kargsE, ContinuousLinearEquiv.apply_symm_apply]
  rw [hfun]
  cases hrev : rev
  · refine MixData.fderiv_ne_of_partial (dT := (υ₀)⁻¹) hΘ hΥ hw0 hwne hFan ?_ ?_
    · have hKconst (u : ℝ) : Rd.kargsE κ D false Bv Cv Ov lgL₀
        (Real.log τ₀) lvL₀ (Real.log u) =
        Rd.kargsE κ D false Bv Cv Ov lgL₀ (Real.log τ₀) lvL₀ lvR₀ := by
          simp [AnnularResidual.kargsE, AnnularResidual.inputE]
      have hlineEq : (fun u => F (τ₀, u)) = fun u =>
        Real.log u - lvL₀ - κ * D * Rd.dQE κ D Bv Cv Ov lgL₀ (Real.log τ₀) -
          K.transfer (Rd.kargsE κ D false Bv Cv Ov lgL₀ (Real.log τ₀) lvL₀ lvR₀) := by
        funext u
        simp [F, lq, lp, lvL, lvR, hrev, AnnularResidual.outputE, hKconst u]
      rw [hlineEq]
      exact (((Real.hasDerivAt_log hυR.ne').sub_const lvL₀).sub_const
        (κ * D * Rd.dQE κ D Bv Cv Ov lgL₀ (Real.log τ₀))).sub_const
        (K.transfer (Rd.kargsE κ D false Bv Cv Ov lgL₀ (Real.log τ₀) lvL₀ lvR₀))
    · exact inv_ne_zero hυR.ne'
  · let S := residualSpec Rd hρ₁ hρ₃ N.profiles.nonconstant κ D
    let input₀ := Rd.inputE κ D true Bv Cv Ov (lq (τ₀, υ₀)) (lp (τ₀, υ₀))
      (lvL (τ₀, υ₀)) (lvR (τ₀, υ₀))
    have hKargBaseR : Rd.kargsE κ D true Bv Cv Ov
        (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) (lvL (τ₀, υ₀)) (lvR (τ₀, υ₀)) = X0 := by
      simpa [hrev] using hKargBase
    have hstateR := hstate
    rw [hrev] at hstateR
    have hSstate : layState S.slow.count S.left.count S.right.count S.ordinaryDimension X0 = input₀ := by
      change layState (N.profiles.count + 1) N.profiles.count N.profiles.count
        N.factor.ordinaryCount X0 = Rd.inputE κ D true Bv Cv Ov
          (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) (lvL (τ₀, υ₀)) (lvR (τ₀, υ₀))
      exact hstateR
    have hwith₀ : withStateB S X0 input₀ = X0 := by
      rw [← hSstate]
      exact withStateB_atState S X0
    have hXstate : layState (N.profiles.count + 1) N.profiles.count N.profiles.count
        N.factor.ordinaryCount X0 = input₀ := by
      change layState (N.profiles.count + 1) N.profiles.count N.profiles.count
        N.factor.ordinaryCount X0 = Rd.inputE κ D true Bv Cv Ov
          (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) (lvL (τ₀, υ₀)) (lvR (τ₀, υ₀))
      exact hstateR
    have hDtransfer : deriv (fun y => K.transfer (withStateB S X0 y)) input₀ ≠ 0 := by
      have hh := hderiv X0 hXdom
      rw [hXstate] at hh
      exact hh
    refine MixData.fderiv_ne_of_partial
      (dT := -((deriv (fun y => K.transfer (withStateB S X0 y)) input₀) * (υ₀)⁻¹))
      hΘ hΥ hw0 hwne hFan ?_ ?_
    ·
      have hKtransferAtWith : AnalyticAt ℝ K.transfer (withStateB S X0 input₀) := by
        simpa [hwith₀] using hKtransfer
      have hT : AnalyticAt ℝ (fun y => K.transfer (withStateB S X0 y)) input₀ :=
        hKtransferAtWith.comp (withStateB_analyticAt S X0)
      have harg : HasDerivAt (fun u : ℝ => Real.log u - lvL₀ +
          κ * D * Rd.dQE κ D Bv Cv Ov (lq (τ₀, υ₀)) (lp (τ₀, υ₀)))
          (υ₀)⁻¹ υ₀ := by
        simpa [sub_eq_add_neg, add_assoc] using
          ((Real.hasDerivAt_log hυR.ne').sub_const lvL₀).add_const
            (κ * D * Rd.dQE κ D Bv Cv Ov (lq (τ₀, υ₀)) (lp (τ₀, υ₀)))
      have hKvary (u : ℝ) : Rd.kargsE κ D true Bv Cv Ov
          (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) (lvL (τ₀, υ₀)) (Real.log u) =
          withStateB S X0 (Rd.inputE κ D true Bv Cv Ov
            (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) (lvL (τ₀, υ₀)) (Real.log u)) := by
        have hk := kargsE_withStateB Rd hρ₁ hρ₃ κ D true Bv Cv Ov
          (lq (τ₀, υ₀)) (lp (τ₀, υ₀)) (lvL (τ₀, υ₀)) (Real.log u) (lvR (τ₀, υ₀))
        rw [hKargBaseR] at hk
        exact hk
      have hlq_u (u : ℝ) : lq (τ₀, u) = lq (τ₀, υ₀) := rfl
      have hlp_u (u : ℝ) : lp (τ₀, u) = lp (τ₀, υ₀) := rfl
      have hlvL_u (u : ℝ) : lvL (τ₀, u) = lvL (τ₀, υ₀) := rfl
      have hlvR_u (u : ℝ) : lvR (τ₀, u) = Real.log u := rfl
      have hlineEq : (fun u => F (τ₀, u)) = -(fun u =>
          K.transfer (withStateB S X0
            (Real.log u - lvL₀ + κ * D * Rd.dQE κ D Bv Cv Ov
              (lq (τ₀, υ₀)) (lp (τ₀, υ₀))))) := by
        funext u
        simp only [F, hrev]
        rw [hlq_u u, hlp_u u, hlvL_u u, hlvR_u u, hKvary u]
        simp [AnnularResidual.outputE, AnnularResidual.inputE, lvL]
      have hchain := hT.differentiableAt.hasDerivAt.comp υ₀ harg
      rw [hlineEq]
      simpa [Function.comp_def, υ₀] using hchain.neg
    · exact neg_ne_zero.mpr (mul_ne_zero hDtransfer (inv_ne_zero hυR.ne'))

end Hilbert16.PowerAnnuli
