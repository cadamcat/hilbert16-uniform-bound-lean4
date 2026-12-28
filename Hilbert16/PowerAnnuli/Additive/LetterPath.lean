import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.Family
import Hilbert16.PowerAnnuli.Additive.LetterDef
import Hilbert16.PowerAnnuli.Additive.LetterPres
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.Pending.GammaConst
import Hilbert16.PowerAnnuli.Additive.Pending.LetterActual
import Hilbert16.PowerAnnuli.Additive.Pending.PathSolution
import Hilbert16.PowerAnnuli.Additive.Pending.PathWeightBetween
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Additive.SubarcPath
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Residual additive letters vanish along actual paths

Along an actual path in the piece whose base point is admitted by a residual
additive letter, the path is a residual path, the invariant is constant, the
weights clear the cut between the ends, so the residual stays in the state
disk; the letter arguments are the residual additive point of the passage
and the normalized residual solves the residual additive equation between
the ends. By uniqueness the kernel transfers the input to the residual at the
outer end, which is the output: the mismatch vanishes.
Source: 10-terminal.tex:486-517, 764-844.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}

/-- A path in the piece near the center of residual data, for a small
tolerance, is a residual path. -/
theorem residualPath_of_path (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) {V : PolynomialVectorField}
    (hV : V.DegreeLE d) {curve : ℝ → Plane} {start finish : ℝ}
    (hsol : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hreg : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region)
    (hω : ‖N.factor.ordinary (A.parameter V) - ω₀‖ < ρ₁) (hε : 0 < ε)
    (hεs : ε ≤ min ρ₁ (min ρ₃ (1 / 2) / C) / 2) :
    ResidualPath Rd V curve start finish := by
  have hb : min ρ₁ (min ρ₃ (1 / 2) / C) / 2 < min ρ₁ (min ρ₃ (1 / 2) / C) := by
    have : 0 < min ρ₁ (min ρ₃ (1 / 2) / C) := lt_of_lt_of_le (by linarith) (by linarith : 2 * ε ≤ _)
    linarith
  have hlt : ∀ s ∈ Icc start finish,
      ‖argProfC (argAt N V curve s)‖ < min ρ₁ (min ρ₃ (1 / 2) / C) :=
    fun s hs => (norm_argProf_argAt_lt hε V curve s (hreg s hs)).trans_le (hεs.trans hb.le)
  refine ⟨hV, hsol, hreg, fun s hs => ⟨?_, ?_⟩, fun s hs => ?_⟩
  · rw [argOrd_argAt]
    have : complexify (N.factor.ordinary (A.parameter V)) - complexify ω₀ =
        complexify (N.factor.ordinary (A.parameter V) - ω₀) := by
      funext l; simp [complexify]
    rw [this, norm_complexify]; exact hω
  · exact (hlt s hs).trans_le (min_le_left _ _)
  · exact (hlt s hs).trans_le (min_le_right _ _)

namespace AnnularResidual

variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)

/-- The residual vanishes at its reference time. -/
theorem zAt_self (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) :
    Rd.zAt V curve s s = 0 := by
  unfold zAt
  by_cases hw : Rd.wAt V curve s = 0
  · rw [hw]; simp
  · rw [div_self hw, Real.log_one]; ring

end AnnularResidual

/-- The ordinary block of a reading point is within its distance of the center. -/
theorem norm_ord_le_readIn (O : Space N.factor.ordinaryCount) (Cf : Space N.profiles.count)
    (lg : ℝ) : ‖O - ω₀‖ ≤ ‖readIn N O Cf lg - readCenter ω₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => ?_
  have := norm_le_pi_norm (readIn N O Cf lg - readCenter ω₀) (Fin.castAdd N.profiles.count l)
  simpa [readIn, readCenter] using this

variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

local notation "XP" V:max eL:max eR:max => Fin.append (annLetterParam L0 N V) (endpointPair eL eR)

/-- The sign of a positive `κ A` with `κ = ±1` is the amplitude sign. -/
theorem ampSign_of_pos (σ : Bool) (V : PolynomialVectorField)
    (h : 0 < sgnB σ * N.amplitude (A.parameter V)) : ampSign N V = sgnB σ := by
  unfold ampSign sgnB at *
  cases σ
  · simp only [Bool.false_eq_true, ite_false, neg_mul, one_mul, Left.neg_pos_iff] at h ⊢
    simp [not_lt.mpr h.le]
  · simp only [ite_true, one_mul] at h ⊢
    simp [h]

namespace ResidualFamily

variable {hρ₁ : 0 < ρ₁} {hρ₃ : 0 < ρ₃} {D : ℕ} {amp inRad pSlack : ℝ}
variable (Fa : ResidualFamily N ρ₁ ρ₃ M C hρ₁ hρ₃ D amp inRad pSlack)

set_option maxHeartbeats 1000000 in
/-- The mismatch of a residual additive letter vanishes at the ends of every
actual path in the piece with admitted base point. -/
theorem addMismatch_path (hc : N.clockPower = 1) (hm : N.statePower = 1) (hD0 : 0 < D)
    (hD : ∀ j, ((D : ℚ) * N.profiles.statePower j).den = 1) (q : Fin Fa.count) (σ rev : Bool)
    (Cw : ℝ) (hamp : amp ≤ 1 / 8) (hε : 0 < ε) (hεs : ε ≤ min ρ₁ (min ρ₃ (1 / 2) / C) / 2)
    (hdrift : ∀ (V : PolynomialVectorField) (curve : ℝ → Plane) (α β : ℝ),
      ResidualPath (Fa.Rd q) V curve α β → (∀ s ∈ Icc α β, Cw ≤ weightAt N V (curve s)) →
      ∀ s₀ ∈ Icc α β, ∀ s ∈ Icc α β, |(Fa.Rd q).zAt V curve s₀ s| < residStateR ρ₁ ρ₃)
    {V : PolynomialVectorField} (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ) (hαβ : α < β)
    (hsol : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hb : XP V (γ α) (γ β) ∈ (Fa.Rd q).addBase L0 i j (sgnB σ) D rev Cw (Fa.K q σ).domain) :
    (Fa.Rd q).addMismatch L0 i j hρ₁ hρ₃ (sgnB σ) rev (Fa.K q σ) (XP V (γ α) (γ β)) = 0 := by
  set Rd := Fa.Rd q with hRd
  have hαI : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβI : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hL := hreg α hαI
  have hR := hreg β hβI
  have hb1 : XP V (γ α) (γ β) ∈ (Fa.Rd q).addPre L0 i j (sgnB σ) D rev Cw := hb.1
  have hdom : (Fa.Rd q).addKargs L0 i j (sgnB σ) D rev (XP V (γ α) (γ β)) ∈ (Fa.K q σ).domain :=
    hb.2
  have hb0 : XP V (γ α) (γ β) ∈ addPre0 L0 i j (Fa.ω₀ q) ρ₁ (sgnB σ) := hb1.1
  obtain ⟨hCL, hCR, hact, -⟩ := hb1.2
  have hch : XP V (γ α) (γ β) ∈ chartSet L0 N.profiles.count N.factor.ordinaryCount i j := hb0.1.1
  obtain ⟨hbL, hbR, hκB⟩ := hb0.2
  obtain ⟨hdL, hdR⟩ := (chartSet_ann_iff L0 N V i j (γ α) (γ β)).mp hch
  rw [rdB_ann] at hκB hCL hCR
  have hκ : ampSign N V = sgnB σ := ampSign_of_pos σ V hκB
  have hlgL : LongLetterData.lgL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i
      (XP V (γ α) (γ β)) = Real.log (clockAt P V (γ α)) := by
    simp only [LongLetterData.lgL, rdClockL_ann L0 N V hV i (γ α) (γ β) hL hdL]
  have hlgR : LongLetterData.lgR L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) j
      (XP V (γ α) (γ β)) = Real.log (clockAt P V (γ β)) := by
    simp only [LongLetterData.lgR, rdClockR_ann L0 N V hV j (γ α) (γ β) hR hdR]
  rw [rdO_ann, rdC_ann, hlgL] at hbL
  rw [rdO_ann, rdC_ann, hlgR] at hbR
  have hsub : ball (readCenter (r := N.profiles.count) (Fa.ω₀ q)) (ρ₁ / 2) ⊆
      ball (readCenter (Fa.ω₀ q)) ρ₁ :=
    ball_subset_ball (by linarith)
  have hω : ‖N.factor.ordinary (A.parameter V) - Fa.ω₀ q‖ < ρ₁ :=
    lt_of_le_of_lt (norm_ord_le_readIn _ _ _) (lt_of_lt_of_le (mem_ball_iff_norm.mp hbL)
      (by linarith))
  have hRP : ResidualPath Rd V γ α β := residualPath_of_path Rd hV hsol hreg hω hε hεs
  have hγc := Rd.gamma_const hc hm hRP α hαI β hβI
  obtain ⟨⟨hwL, hwR⟩, -, ⟨hactL, hactR⟩, hk, hout⟩ :=
    Rd.addLetter_actual L0 i j (sgnB σ) hD0 rev hV hL hR hdL hdR hκ (hsub hbL) (hsub hbR) hγc
  -- the weights clear the cut along the path
  rw [rdB_ann] at hwL hwR
  have hCL' : Cw < weightAt N V (γ α) := by rw [← hwL]; exact hCL
  have hCR' : Cw < weightAt N V (γ β) := by rw [← hwR]; exact hCR
  have hws : ∀ s ∈ Icc α β, Cw ≤ weightAt N V (γ s) := fun s hs =>
    (lt_min hCL' hCR').le.trans (path_weight_between N hV hαβ.le hsol hreg hs)
  have hz := hdrift V γ α β hRP hws
  -- the passage data
  have hKd := Fa.dom q σ
  rw [hk, hKd] at hdom
  rw [← hκ] at hdom
  have hz' : ∀ (tq tp : ℝ), tq ∈ Icc α β → tp ∈ Icc α β →
      ∀ s ∈ uIcc tq tp, |Rd.zAt V γ α s| < residStateR ρ₁ ρ₃ := by
    intro tq tp htq htp s hs
    have : s ∈ Icc α β := by
      rcases le_total tq tp with h | h
      · rw [uIcc_of_le h] at hs; exact ⟨htq.1.trans hs.1, hs.2.trans htp.2⟩
      · rw [uIcc_of_ge h] at hs; exact ⟨htp.1.trans hs.1, hs.2.trans htq.2⟩
    exact hz α hαI s this
  have hlay : ∀ (tq tp : ℝ), layState (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount (Rd.addPhysPoint (ampSign N V) D V γ tq tp α) =
        Rd.zAt V γ α tq := by
    intro tq tp
    rw [← additiveLayout_state]
    unfold AnnularResidual.addPhysPoint
    rw [ContinuousLinearEquiv.apply_symm_apply]
  unfold AnnularResidual.addMismatch
  rw [hk, hout]
  cases rev
  · -- forward: inner end on the left
    simp only [lgIn, lgOut, Bool.false_eq_true, ite_false] at hact hdom ⊢
    rw [hactL, hactR] at hact
    obtain ⟨y, hy0, hy1, hyd, hyb⟩ := Rd.additive_path_solution hc hm hρ₁ hρ₃ hRP hD0 hD hαI hβI
      (Or.inl rfl) hact (Fa.thr_large q σ) hamp hdom (hz' α β hαI hβI)
    have hdomK : Rd.addPhysPoint (sgnB σ) D V γ α β α ∈ (Fa.K q σ).domain := by
      rw [hKd, ← hκ]; exact hdom
    have ht := Fa.uniq q σ _ hdomK y (by rw [← hκ, hlay]; exact hy0)
      (by rw [← hκ]; exact hyd) (fun t ht => by rw [sub_zero]; exact hyb t ht)
    rw [ht, hy1, sub_self]
  · -- reversed: inner end on the right
    simp only [lgIn, lgOut, ite_true] at hact hdom ⊢
    rw [hactL, hactR] at hact
    obtain ⟨y, hy0, hy1, hyd, hyb⟩ := Rd.additive_path_solution hc hm hρ₁ hρ₃ hRP hD0 hD hβI hαI
      (Or.inr rfl) hact (Fa.thr_large q σ) hamp hdom (hz' β α hβI hαI)
    have hdomK : Rd.addPhysPoint (sgnB σ) D V γ β α α ∈ (Fa.K q σ).domain := by
      rw [hKd, ← hκ]; exact hdom
    have ht := Fa.uniq q σ _ hdomK y (by rw [← hκ, hlay]; exact hy0)
      (by rw [← hκ]; exact hyd) (fun t ht => by rw [sub_zero]; exact hyb t ht)
    rw [ht, hy1, Rd.zAt_self, sub_self]

end ResidualFamily

end Hilbert16.PowerAnnuli
