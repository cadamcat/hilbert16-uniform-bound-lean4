import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.TerminalModels.AnnulusFieldFamily
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusMasterField
import Hilbert16.TerminalModels.ContactClockPowers
/-! # One frame for every later annulus built on the master field

The ordinary arguments of the master field range over a compact set: the
original factor arguments at the pinned generators stay in a fixed ball
inside the larger room, the rate coefficients are bounded, and the two-term
rate at zero generators keeps a fixed lower bound. Hence one frame serves
every piece whose scalar is an amplitude times a monomial times the master
field at generators below a fixed multiple of the later tolerance.
Source: 09-subdivision.tex:233–261,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {k r : ℕ} {α : Type*}

/-! ### Ordinary accessors -/

def oO (β : Fin (k + r + 2) → α) : Fin k → α := fun i => β (Fin.castAdd 2 (Fin.castAdd r i))
def oXp (β : Fin (k + r + 2) → α) : Fin r → α := fun j => β (Fin.castAdd 2 (Fin.natAdd k j))
def oAo (β : Fin (k + r + 2) → α) : α := β (Fin.natAdd (k + r) 0)
def oGo (β : Fin (k + r + 2) → α) : α := β (Fin.natAdd (k + r) 1)

/-- The original factor argument of an ordinary vector, at state zero. -/
def oBase [Zero α] (β : Fin (k + r + 2) → α) : Fin (k + r + 1) → α :=
  Fin.append (Fin.append (oO β) (oXp β)) (fun _ : Fin 1 => 0)

@[simp] theorem oO_mkOrd (o : Fin k → α) (Xp : Fin r → α) (a0 g0 : α) :
    oO (mkOrd o Xp a0 g0) = o := by funext i; simp [oO, mkOrd, Fin.append_left]
@[simp] theorem oXp_mkOrd (o : Fin k → α) (Xp : Fin r → α) (a0 g0 : α) :
    oXp (mkOrd o Xp a0 g0) = Xp := by funext i; simp [oXp, mkOrd, Fin.append_left, Fin.append_right]
@[simp] theorem oAo_mkOrd (o : Fin k → α) (Xp : Fin r → α) (a0 g0 : α) :
    oAo (mkOrd o Xp a0 g0) = a0 := by simp [oAo, mkOrd, Fin.append_right]
@[simp] theorem oGo_mkOrd (o : Fin k → α) (Xp : Fin r → α) (a0 g0 : α) :
    oGo (mkOrd o Xp a0 g0) = g0 := by simp [oGo, mkOrd, Fin.append_right]

/-- The compact set of admissible ordinary arguments. -/
def masterBaseSet (F0 : BoundedAnalyticField (k + r + 1)) (C : ComplexSpace (k + r + 1))
    (R c : ℝ) : Set (ComplexSpace (k + r + 2)) :=
  {β | dist (oBase β) C ≤ 3 / 2 * R ∧ ‖oAo β‖ ≤ 1 ∧ ‖oGo β‖ ≤ 1 ∧
    c ≤ ‖oAo β + oGo β * F0.value (oBase β)‖}

theorem continuous_oBase : Continuous (fun β : ComplexSpace (k + r + 2) => oBase β) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simpa [oBase, oO, Fin.append_left] using continuous_apply _
    | right j => simpa [oBase, oXp, Fin.append_left, Fin.append_right] using continuous_apply _
  | right i => simpa [oBase, Fin.append_right] using continuous_const

theorem norm_le_of_oBase (β : ComplexSpace (k + r + 2)) :
    ‖β‖ ≤ max ‖oBase β‖ (max ‖oAo β‖ ‖oGo β‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    have h := norm_le_pi_norm (oBase β) (Fin.castAdd 1 i)
    simp only [oBase, Fin.append_left] at h
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, oO] at h
      exact h.trans (le_max_left _ _)
    | right j =>
      simp only [Fin.append_right, oXp] at h
      exact h.trans (le_max_left _ _)
  | right i =>
    refine le_max_of_le_right ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _

theorem masterBaseSet_compact (F0 : BoundedAnalyticField (k + r + 1))
    (C : ComplexSpace (k + r + 1)) {R : ℝ} (hR : 0 < R) (hroom : ball C (2 * R) ⊆ F0.domain)
    (c : ℝ) : IsCompact (masterBaseSet F0 C R c) := by
  set K1 : Set (ComplexSpace (k + r + 2)) :=
    {β | dist (oBase β) C ≤ 3 / 2 * R} ∩ ({β | ‖oAo β‖ ≤ 1} ∩ {β | ‖oGo β‖ ≤ 1})
  have hK1 : IsClosed K1 := by
    refine (isClosed_le (continuous_oBase.dist continuous_const) continuous_const).inter
      ((isClosed_le (continuous_apply _).norm continuous_const).inter
        (isClosed_le (continuous_apply _).norm continuous_const))
  have hcont : ContinuousOn (fun β : ComplexSpace (k + r + 2) =>
      ‖oAo β + oGo β * F0.value (oBase β)‖) K1 := by
    have hF : ContinuousOn (fun β : ComplexSpace (k + r + 2) => F0.value (oBase β)) K1 :=
      (F0.analytic.continuousOn.mono hroom).comp continuous_oBase.continuousOn
        (fun β hβ => mem_ball.mpr (lt_of_le_of_lt hβ.1 (by linarith)))
    have hA : Continuous (fun β : ComplexSpace (k + r + 2) => oAo β) := continuous_apply _
    have hG : Continuous (fun β : ComplexSpace (k + r + 2) => oGo β) := continuous_apply _
    exact (hA.continuousOn.add (hG.continuousOn.mul hF)).norm
  have hclosed : IsClosed (masterBaseSet F0 C R c) := by
    have h := hcont.preimage_isClosed_of_isClosed hK1 (isClosed_Ici (a := c))
    convert h using 1
    ext β
    simp only [masterBaseSet, K1, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici]
    tauto
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (isBounded_closedBall (x := (0 : ComplexSpace (k + r + 2))) (r := ‖C‖ + 3 / 2 * R + 1)).subset
    fun β hβ => ?_
  rw [mem_closedBall, dist_zero_right]
  refine (norm_le_of_oBase β).trans (max_le ?_ (max_le ?_ ?_))
  · have := norm_le_norm_add_norm_sub' (oBase β) C
    rw [← dist_eq_norm] at this
    linarith [hβ.1]
  · linarith [hβ.2.1, norm_nonneg C]
  · linarith [hβ.2.2.1, norm_nonneg C]

theorem oBase_complexify (β : Space (k + r + 2)) :
    oBase (complexify β) = complexify (oBase β) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simp [oBase, oO, complexify, Fin.append_left]
    | right j => simp [oBase, oXp, complexify, Fin.append_left, Fin.append_right]
  | right i => simp [oBase, complexify, Fin.append_right]

theorem mArg_append_zero (ea es : Fin r → ℝ) (β : ComplexSpace (k + r + 2)) :
    mArg ea es (Fin.append β (0 : ComplexSpace (4 + r))) = oBase β := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simp [mArg, oBase, mO, oO, mOrd, Fin.append_left]
    | right j =>
      simp [mArg, oBase, mXp, mY, oXp, mOrd, mGen, mT, mW, Fin.append_left, Fin.append_right,
        contactComplexPower_zero]
  | right i => simp [mArg, oBase, Fin.append_right]

theorem masterBaseSet_normalization (F0 : BoundedAnalyticField (k + r + 1))
    (C : ComplexSpace (k + r + 1)) {R : ℝ} (hR : 0 < R) (hroom : ball C (2 * R) ⊆ F0.domain)
    {c : ℝ} (hc : 0 < c) (e : Fin 4 → ℝ) (ea es : Fin r → ℝ) :
    ∀ β ∈ masterBaseSet F0 C R c, Fin.append β (0 : ComplexSpace (4 + r)) ∈
      profileNormalizationDomain (masterField F0 e ea es) := by
  intro β hβ
  have hT : mT (Fin.append β (0 : ComplexSpace (4 + r))) = 0 := by
    simp [mT, mGen, Fin.append_right]
  have hW : mW (Fin.append β (0 : ComplexSpace (4 + r))) = 0 := by
    simp [mW, mGen, Fin.append_right]
  have hAg : mAg (Fin.append β (0 : ComplexSpace (4 + r))) = 0 := by
    simp [mAg, mGen, Fin.append_right]
  have hGg : mGg (Fin.append β (0 : ComplexSpace (4 + r))) = 0 := by
    simp [mGg, mGen, Fin.append_right]
  have hAo : mAo (Fin.append β (0 : ComplexSpace (4 + r))) = oAo β := by
    simp [mAo, oAo, mOrd, Fin.append_left]
  have hGo : mGo (Fin.append β (0 : ComplexSpace (4 + r))) = oGo β := by
    simp [mGo, oGo, mOrd, Fin.append_left]
  have hdom : Fin.append β (0 : ComplexSpace (4 + r)) ∈ (masterField F0 e ea es).domain := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hT, norm_zero]; norm_num
    · rw [hW, norm_zero]; norm_num
    · rw [hAo, hAg, add_zero]; linarith [hβ.2.1]
    · rw [hGo, hGg, add_zero]; linarith [hβ.2.2.1]
    · change mArg ea es _ ∈ F0.domain
      rw [mArg_append_zero]
      exact hroom (mem_ball.mpr (lt_of_le_of_lt hβ.1 (by linarith)))
  have hbase : profileBase (k + r + 2) (4 + r) (Fin.append β 0) = Fin.append β 0 :=
    profileBase_append _ _ β 0
  refine ⟨hdom, by rw [hbase]; exact hdom, ?_⟩
  rw [hbase]
  change masterValue F0 e ea es _ ≠ 0
  unfold masterValue
  rw [hT, hW, hAg, hGg, hAo, hGo, mArg_append_zero, contactComplexPower_zero,
    contactComplexPower_zero, contactComplexPower_zero, contactComplexPower_zero]
  simp only [one_mul, mul_one, add_zero]
  intro h
  have := hβ.2.2.2
  rw [h, norm_zero] at this
  linarith

/-- Amplitudes of the bin families: a definable amplitude times a rational
power of the absolute value of a definable center. -/
theorem bin_amp_definable {n : ℕ} {g τc : Space n → ℝ} (hg : GloballySubanalyticOn univ g)
    (hτc : GloballySubanalyticOn univ τc) (q : ℚ) :
    GloballySubanalyticOn univ (fun p => g p * |τc p| ^ ((q : ℝ) - 1)) := by
  have h := globallySubanalyticOn_rpow_rat (globallySubanalyticOn_abs hτc)
    (fun p _ => abs_nonneg _) (q - 1)
  have he : ((q - 1 : ℚ) : ℝ) = (q : ℝ) - 1 := by push_cast; ring
  rw [he] at h
  exact globallySubanalyticOn_mul hg h

/-- One frame for every later annulus built on the master field.
Source: 09-subdivision.tex:233–261,556–650. -/
theorem master_family_framed {d a : ℕ} {A : PolynomialFieldFamily d a}
    (F0 : BoundedAnalyticField (k + r + 1))
    (C : ComplexSpace (k + r + 1)) {R : ℝ} (hR : 0 < R) (hroom : ball C (2 * R) ⊆ F0.domain)
    {c : ℝ} (hc : 0 < c) (e : Fin 4 → ℝ) (ea es : Fin r → ℝ) (cp sp : Fin (4 + r) → ℚ)
    (hnc : ∀ j, cp j ≠ 0 ∨ sp j ≠ 0) (lam : ℚ) (m : ℤ) (hrate : m = 1 → lam ≠ 0) :
    ∃ (F : TerminalAnalyticFrame) (θ : ℝ), 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ (Q : ScalarIdentityPiece A) (o : Space a → Space (k + r + 2))
        (coef : Fin (4 + r) → Space a → ℝ) (amp : Space a → ℝ),
        (∀ i, GloballySubanalyticOn univ (fun p => o p i)) →
        GloballySubanalyticOn univ amp → Q.HasLiteralChartAtlas →
        (∀ x ∈ Q.region,
          dist (complexify (oBase (o (fun i => x (Fin.castAdd 2 i))))) C ≤ 3 / 2 * R ∧
          |oAo (o (fun i => x (Fin.castAdd 2 i)))| ≤ 1 ∧
          |oGo (o (fun i => x (Fin.castAdd 2 i)))| ≤ 1 ∧
          c ≤ |oAo (o (fun i => x (Fin.castAdd 2 i))) + oGo (o (fun i => x (Fin.castAdd 2 i))) *
            F0.realValue (oBase (o (fun i => x (Fin.castAdd 2 i))))| ∧
          0 < (Q.coordinate x).2 ∧ amp (fun i => x (Fin.castAdd 2 i)) ≠ 0 ∧
          ‖(genProfiles coef cp sp hnc).value (fun i => x (Fin.castAdd 2 i))
            (Q.coordinate x).1 (Q.coordinate x).2‖ < θ * η ∧
          complexify (mRealArg ea es (Fin.append (o (fun i => x (Fin.castAdd 2 i)))
            ((genProfiles coef cp sp hnc).value (fun i => x (Fin.castAdd 2 i))
              (Q.coordinate x).1 (Q.coordinate x).2))) ∈ F0.domain ∧
          Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) =
            amp (fun i => x (Fin.castAdd 2 i)) * Real.rpow (Q.coordinate x).1 (lam : ℝ) *
              (Q.coordinate x).2 ^ m *
              masterReal F0 e ea es (Fin.append (o (fun i => x (Fin.castAdd 2 i)))
                ((genProfiles coef cp sp hnc).value (fun i => x (Fin.castAdd 2 i))
                  (Q.coordinate x).1 (Q.coordinate x).2))) →
        HasFramedSubdivision Q F η := by
  obtain ⟨F, θ0, hθ0, hfam⟩ := annulus_family_framed (A := A) (masterField F0 e ea es)
    (masterBaseSet_compact F0 C hR hroom c)
    (masterBaseSet_normalization F0 C hR hroom hc e ea es) cp sp hnc lam m hrate
  refine ⟨F, min θ0 (1 / 4), lt_min hθ0 (by norm_num), min_le_right _ _,
    fun η hη hη1 Q o coef amp ho hampd hatlas hx =>
      hfam η hη hη1 Q o coef amp ho hampd hatlas fun x hxQ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx x hxQ
  set p : Space a := fun i => x (Fin.castAdd 2 i)
  set X := (genProfiles coef cp sp hnc).value p (Q.coordinate x).1 (Q.coordinate x).2
  have hθη : min θ0 (1 / 4) * η ≤ θ0 * η :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hη.le
  have hθ4 : min θ0 (1 / 4) * η ≤ 1 / 4 := by
    have := min_le_right θ0 (1 / 4)
    have : min θ0 (1 / 4) * η ≤ 1 / 4 * 1 :=
      mul_le_mul this hη1 hη.le (by norm_num)
    linarith
  have hXn : ‖X‖ < 1 / 4 := lt_of_lt_of_le h7 hθ4
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h5, h6, lt_of_lt_of_le h7 hθη, ?_⟩
  · rw [oBase_complexify]; exact h1
  · simpa [oAo, complexify, Complex.norm_real] using h2
  · simpa [oGo, complexify, Complex.norm_real] using h3
  · have hdomB : complexify (oBase (o p)) ∈ F0.domain :=
      hroom (mem_ball.mpr (lt_of_le_of_lt h1 (by linarith)))
    have him : (F0.value (complexify (oBase (o p)))).im = 0 := F0.real_values _ hdomB
    have hval : F0.value (complexify (oBase (o p))) = ((F0.realValue (oBase (o p)) : ℝ) : ℂ) :=
      Complex.ext (by rfl) (by simpa using him)
    rw [oBase_complexify, hval]
    have e1 : oAo (complexify (o p)) = ((oAo (o p) : ℝ) : ℂ) := rfl
    have e2 : oGo (complexify (o p)) = ((oGo (o p) : ℝ) : ℂ) := rfl
    rw [e1, e2, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    exact h4
  · rw [h9, masterField_realValue F0 e ea es _ ?_ ?_ h8]
    · have h := norm_le_pi_norm X (Fin.castAdd r 0)
      have hT : mT (Fin.append (o p) X) = X (Fin.castAdd r 0) :=
        Fin.append_right (o p) X (Fin.castAdd r 0)
      rw [hT]
      rw [Real.norm_eq_abs] at h
      linarith
    · have h := norm_le_pi_norm X (Fin.castAdd r 1)
      have hW : mW (Fin.append (o p) X) = X (Fin.castAdd r 1) :=
        Fin.append_right (o p) X (Fin.castAdd r 1)
      rw [hW]
      rw [Real.norm_eq_abs] at h
      linarith

#print axioms master_family_framed

end Hilbert16.TerminalModels
