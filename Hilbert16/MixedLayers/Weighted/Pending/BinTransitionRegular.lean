import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinChildBall
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # Joint value and child-domain certificates for bin transitions -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Raising the pole order by one shrinks the Cauchy radius when `δ ≤ 1 ≤ C₀ W`. -/
private lemma radius_succ_le (m N : ℕ) (C₀ ε₀ W delta : ℝ) (hC1 : 1 ≤ C₀) (hε0 : 0 ≤ ε₀)
    (hW : 1 ≤ W) (hδ : 0 < delta) (hδ1 : delta ≤ 1) :
    ε₀ * delta ^ (N + 1) / (C₀ * W) ^ (m + 1 + (N + 1)) ≤
      ε₀ * delta ^ N / (C₀ * W) ^ (m + 1 + N) := by
  have hC0 : 0 ≤ C₀ := zero_le_one.trans hC1
  have hB1 : 1 ≤ C₀ * W := hC1.trans (le_mul_of_one_le_right hC0 hW)
  have hB : 0 < C₀ * W := zero_lt_one.trans_le hB1
  have hδB : delta ≤ C₀ * W := hδ1.trans hB1
  rw [div_le_div_iff₀ (pow_pos hB _) (pow_pos hB _)]
  rw [show m + 1 + (N + 1) = (m + 1 + N) + 1 by omega]
  rw [pow_succ delta N, pow_succ (C₀ * W) (m + 1 + N)]
  rw [mul_assoc, mul_assoc (delta ^ N) delta ((C₀ * W) ^ (m + 1 + N)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hε0 (pow_nonneg hδ.le _))
  rw [mul_comm ((C₀ * W) ^ (m + 1 + N)) (C₀ * W)]
  exact mul_le_mul_of_nonneg_right hδB (pow_nonneg hB.le _)

/-- A larger pole order shrinks the same Cauchy factor. -/
private lemma radius_pow_le (m Np d : ℕ) (C₀ ε₀ W delta : ℝ) (hC1 : 1 ≤ C₀) (hε0 : 0 ≤ ε₀)
    (hW : 1 ≤ W) (hδ : 0 < delta) (hδ1 : delta ≤ 1) :
    ε₀ * delta ^ (Np + d) / (C₀ * W) ^ (m + 1 + (Np + d)) ≤
      ε₀ * delta ^ Np / (C₀ * W) ^ (m + 1 + Np) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show Np + (d + 1) = (Np + d) + 1 by omega]
      exact (radius_succ_le m (Np + d) C₀ ε₀ W delta hC1 hε0 hW hδ hδ1).trans ih

/-- The joint radius is at most either input radius: larger `Np` and `C₀`, smaller `ε₀`. -/
private lemma poleCauchyRadius_joint_le (m Np Np' : ℕ) (C₀ C₀' ε₀ ε₀' W delta : ℝ)
    (hNp : Np ≤ Np') (hC : C₀ ≤ C₀') (hε : ε₀' ≤ ε₀) (hC1 : 1 ≤ C₀) (hε0 : 0 < ε₀)
    (hW : 1 ≤ W) (hδ : 0 < delta) (hδ1 : delta ≤ 1) :
    poleCauchyRadius m Np' C₀' ε₀' 0 W 0 delta ≤
      poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta := by
  simp only [poleCauchyRadius, zero_mul, neg_zero, Real.exp_zero, mul_one]
  have hC0 : 0 ≤ C₀ := zero_le_one.trans hC1
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hCW : 1 ≤ C₀ * W := hC1.trans (le_mul_of_one_le_right hC0 hW)
  have hC'0 : 0 ≤ C₀' := hC0.trans hC
  have hden_le : (C₀ * W) ^ (m + 1 + Np') ≤ (C₀' * W) ^ (m + 1 + Np') :=
    pow_le_pow_left₀ (mul_nonneg hC0 hW0) (mul_le_mul_of_nonneg_right hC hW0) _
  have hεstep :
      ε₀' * delta ^ Np' / (C₀' * W) ^ (m + 1 + Np') ≤
        ε₀ * delta ^ Np' / (C₀' * W) ^ (m + 1 + Np') :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε (pow_nonneg hδ.le _))
      (pow_nonneg (mul_nonneg hC'0 hW0) _)
  have hCstep :
      ε₀ * delta ^ Np' / (C₀' * W) ^ (m + 1 + Np') ≤
        ε₀ * delta ^ Np' / (C₀ * W) ^ (m + 1 + Np') :=
    div_le_div_of_nonneg_left (mul_nonneg hε0.le (pow_nonneg hδ.le _))
      (pow_pos (zero_lt_one.trans_le hCW) _) hden_le
  have hNstep :
      ε₀ * delta ^ Np' / (C₀ * W) ^ (m + 1 + Np') ≤
        ε₀ * delta ^ Np / (C₀ * W) ^ (m + 1 + Np) := by
    rw [show Np' = Np + (Np' - Np) from (Nat.add_sub_of_le hNp).symm]
    exact radius_pow_le m Np (Np' - Np) C₀ ε₀ W delta hC1 hε0.le hW hδ hδ1
  exact hεstep.trans (hCstep.trans hNstep)

/-- A smaller `ρ` and a larger `Np` only tighten the current-argument allowance when `δ / W ≤ 1`. -/
private lemma current_allowance_le (Np Np' : ℕ) (ρ ρ' W delta : ℝ) (hNp : Np ≤ Np') (hρ : ρ' ≤ ρ)
    (hρ' : 0 ≤ ρ') (hW : 1 ≤ W) (hδ : 0 < delta) (hδ1 : delta ≤ 1) :
    ρ' * (delta / W) ^ Np' / 4 ≤ ρ * (delta / W) ^ Np / 4 := by
  have hbase : delta / W ≤ 1 := (div_le_one (zero_lt_one.trans_le hW)).2 (hδ1.trans hW)
  have hpow : (delta / W) ^ Np' ≤ (delta / W) ^ Np :=
    pow_le_pow_of_le_one (div_nonneg hδ.le (zero_le_one.trans hW)) hbase hNp
  have hmul : ρ' * (delta / W) ^ Np' ≤ ρ * (delta / W) ^ Np :=
    mul_le_mul hρ hpow (pow_nonneg (div_nonneg hδ.le (zero_le_one.trans hW)) _) (hρ'.trans hρ)
  exact div_le_div_of_nonneg_right hmul (by norm_num)

/-- The value factor grows when `Np` grows, for a fixed positive `ρ`, while `δ ≤ 1`. -/
private lemma value_factor_Np_le (Np Np' Nw : ℕ) (ρ W delta : ℝ) (hNp : Np ≤ Np') (hρ : 0 < ρ)
    (hW : 1 ≤ W) (hδ : 0 < delta) (hδ1 : delta ≤ 1) :
    delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw ≤
      delta⁻¹ ^ Np' * (W / (ρ * delta ^ Np')) ^ Nw := by
  have hinv : 1 ≤ delta⁻¹ := one_le_inv_iff₀.2 ⟨hδ, hδ1⟩
  have hA : delta⁻¹ ^ Np ≤ delta⁻¹ ^ Np' := pow_le_pow_right₀ hinv hNp
  have hδpow : delta ^ Np' ≤ delta ^ Np := pow_le_pow_of_le_one hδ.le hδ1 hNp
  have hden : ρ * delta ^ Np' ≤ ρ * delta ^ Np := mul_le_mul_of_nonneg_left hδpow hρ.le
  have hden' : 0 < ρ * delta ^ Np' := mul_pos hρ (pow_pos hδ _)
  have hB : W / (ρ * delta ^ Np) ≤ W / (ρ * delta ^ Np') :=
    div_le_div_of_nonneg_left (zero_le_one.trans hW) hden' hden
  have hB0 : 0 ≤ W / (ρ * delta ^ Np) :=
    div_nonneg (zero_le_one.trans hW) (mul_nonneg hρ.le (pow_nonneg hδ.le _))
  exact mul_le_mul hA (pow_le_pow_left₀ hB0 hB Nw) (pow_nonneg hB0 _)
    (pow_nonneg (inv_nonneg.2 hδ.le) _)

/-- The value factor grows when `ρ` shrinks, at a fixed order. -/
private lemma value_factor_ρ_le (Np Nw : ℕ) (ρ ρ' W delta : ℝ) (hρ : ρ' ≤ ρ) (hρ' : 0 < ρ')
    (hW : 1 ≤ W) (hδ : 0 < delta) :
    delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw ≤
      delta⁻¹ ^ Np * (W / (ρ' * delta ^ Np)) ^ Nw := by
  have hden : ρ' * delta ^ Np ≤ ρ * delta ^ Np := mul_le_mul_of_nonneg_right hρ (pow_nonneg hδ.le _)
  have hden' : 0 < ρ' * delta ^ Np := mul_pos hρ' (pow_pos hδ _)
  have hB : W / (ρ * delta ^ Np) ≤ W / (ρ' * delta ^ Np) :=
    div_le_div_of_nonneg_left (zero_le_one.trans hW) hden' hden
  have hB0 : 0 ≤ W / (ρ * delta ^ Np) := div_nonneg (zero_le_one.trans hW) (hden'.le.trans hden)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB Nw) (pow_nonneg (inv_nonneg.2 hδ.le) _)

/-- After `M` is replaced by a larger nonnegative constant, the value right-hand side only grows. -/
private lemma transition_rhs_le (Np Np' Nw : ℕ) (Cst M M' ρ ρ' W delta S : ℝ) (hNp : Np ≤ Np')
    (hρ : ρ' ≤ ρ) (hM : M ≤ M') (hCst : 0 ≤ Cst) (hM' : 0 ≤ M') (hρ' : 0 < ρ') (hρ0 : 0 < ρ)
    (hW : 1 ≤ W) (hδ : 0 < delta) (hδ1 : delta ≤ 1) (hS : 0 ≤ S) :
    Cst * M * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw * S ≤
      Cst * M' * delta⁻¹ ^ Np' * (W / (ρ' * delta ^ Np')) ^ Nw * S := by
  have hF : delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw ≤
      delta⁻¹ ^ Np' * (W / (ρ' * delta ^ Np')) ^ Nw :=
    (value_factor_Np_le Np Np' Nw ρ W delta hNp hρ0 hW hδ hδ1).trans
      (value_factor_ρ_le Np' Nw ρ ρ' W delta hρ hρ' hW hδ)
  have hF0 : 0 ≤ delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 hδ.le) _)
      (pow_nonneg (div_nonneg (zero_le_one.trans hW) (mul_pos hρ0 (pow_pos hδ _)).le) _)
  have hMF : M * (delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw) ≤
      M' * (delta⁻¹ ^ Np' * (W / (ρ' * delta ^ Np')) ^ Nw) :=
    (mul_le_mul_of_nonneg_right hM hF0).trans (mul_le_mul_of_nonneg_left hF hM')
  have hleft : Cst * M * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw * S =
      (M * (delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw)) * (Cst * S) := by ring
  have hright : Cst * M' * delta⁻¹ ^ Np' * (W / (ρ' * delta ^ Np')) ^ Nw * S =
      (M' * (delta⁻¹ ^ Np' * (W / (ρ' * delta ^ Np')) ^ Nw)) * (Cst * S) := by ring
  rw [hleft, hright]
  exact mul_le_mul_of_nonneg_right hMF (mul_nonneg hCst hS)

/- Proof sketch. Choose witnesses from the value field and the child-domain certificate.
Use their maximum Np and C₀, minimum positive ρ, ε₀ and e₀, and max(1,M) for the value
constant. Because δ/W≤1 and C₀W≥1, the new current bound is stronger and the new radius
is smaller than both old radii. Both domain conclusions therefore hold. The value RHS only
increases with the new Np, smaller ρ and nonnegative enlarged M. Keep N,Nw and the dropped
pairs from the old value estimate. The complete existential retains both properties.
Source: `08-mixed.tex:646–675,1132–1134,1152–1183`. -/
/-- A child-domain certificate and the bin value estimate have a common choice of constants
on a quantitative ball, with both domains and the value bound retained together.
Source: `08-mixed.tex:646–675,1132–1134,1152–1183`. -/
theorem MixedWeightedChart.bin_transition_regular_of_child_ball (X : MixedWeightedChart word A) (hchild : X.BinChildBall) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hj : j < m) (hl : X.lead.val < j) (hb : j < X.binLimit) (α : Space j) (cut : ℝ) :
    ∃ (N Nw Np : ℕ) (Cst ρ M C₀ ε₀ e₀ : ℝ), 0 ≤ Cst ∧ 0 ≤ M ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 < e₀ ∧
      (∀ q ∈ (X.basePres ν hν).droppedPairs j hj α cut N,
        cut ≤ (X.basePres ν hν).nodeExponent j hj (q.1 + q.2)) ∧
      ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, (X.basePres ν hν).Matches (j + 1) hj (Fin.snoc α a) β) → a ∈ terms) →
        ∀ (x₀ : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
          x₀ ∈ (X.pres ν hν (bandStage X.binNode j) p).extractDomain j →
          complexOrdinaryPart x₀ ∈ X.boxRoom →
          (∀ l : Fin m, j ≤ l.val → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
          (j ≤ X.binNode.val → (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt j x₀) ∧
            poleRatioSector (X.poleInverseRadius ν hν)
              ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) ∧
            (X.poleLattices ν hν j).Separated
              ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) delta ∧
            ‖(X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)‖ ≤ W ∧
            ∃ delta' : ℝ, 0 < delta' ∧
              (X.poleLattices ν hν j).Separated
                ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) delta' ∧
              X.detuning ν hν j x₀ ≤ e₀ * delta') →
          (∀ t, ¬ (X.basePres ν hν).Early j t → ‖(X.basePres ν hν).argument t x₀‖ ≤ e₀) →
          (∀ t, (X.basePres ν hν).Current j t →
            ‖(X.basePres ν hν).argument t x₀‖ ≤ ρ * (delta / W) ^ Np / 4) →
          (∀ t, ‖(X.basePres ν hν).shifted (j + 1) t x₀‖ ≤ W) →
          ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta),
          binModulus X.baseExtension X.binNode x ∈ binRange p →
          x ∈ (X.pres ν hν (bandStage X.binNode j) p).extractDomain j ∧
          x ∈ (X.pres ν hν (bandStage X.binNode j) p).extractDomain (j + 1) ∧
          ‖(X.pres ν hν (bandStage X.binNode j) p).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales X.baseExtension x ⟨j, hj⟩) *
                (X.pres ν hν (bandStage X.binNode j) p).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            Cst * M * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
              ∑ q ∈ (X.basePres ν hν).droppedPairs j hj α cut N,
                ‖Complex.exp (-((X.basePres ν hν).nodeExponent j hj (q.1 + q.2) : ℂ) *
                  flagScales X.baseExtension x ⟨j, hj⟩)‖ := by
  obtain ⟨N, Nw, Np₁, Cst, ρ₁, M₁, C₀₁, ε₀₁, e₀₁, hCst, hρ₁pos, hρ₁le, hC₀₁, hε₀₁, he₀₁, hdrop,
      hval⟩ :=
    X.bin_transition_estimate ν hν j hj hl hb α cut
  obtain ⟨Np₂, ρ₂, C₀₂, ε₀₂, e₀₂, hρ₂pos, _, hC₀₂, hε₀₂, he₀₂, hchild⟩ :=
    hchild ν hν j hj hl hb
  set Np := max Np₁ Np₂ with hNpDef
  set C₀ := max C₀₁ C₀₂ with hCDef
  set ρ := min ρ₁ ρ₂ with hρDef
  set ε₀ := min ε₀₁ ε₀₂ with hεDef
  set e₀ := min e₀₁ e₀₂ with heDef
  set M := max M₁ (1 : ℝ) with hMDef
  have hNp₁ : Np₁ ≤ Np := by rw [hNpDef]; exact le_max_left _ _
  have hNp₂ : Np₂ ≤ Np := by rw [hNpDef]; exact le_max_right _ _
  have hC₁ : C₀₁ ≤ C₀ := by rw [hCDef]; exact le_max_left _ _
  have hC₂ : C₀₂ ≤ C₀ := by rw [hCDef]; exact le_max_right _ _
  have hρ₁ge : ρ ≤ ρ₁ := by rw [hρDef]; exact min_le_left _ _
  have hρ₂ge : ρ ≤ ρ₂ := by rw [hρDef]; exact min_le_right _ _
  have hε₁ : ε₀ ≤ ε₀₁ := by rw [hεDef]; exact min_le_left _ _
  have hε₂ : ε₀ ≤ ε₀₂ := by rw [hεDef]; exact min_le_right _ _
  have he₁ : e₀ ≤ e₀₁ := by rw [heDef]; exact min_le_left _ _
  have he₂ : e₀ ≤ e₀₂ := by rw [heDef]; exact min_le_right _ _
  have hM₁le : M₁ ≤ M := by rw [hMDef]; exact le_max_left _ _
  have hM0 : 0 ≤ M := by rw [hMDef]; exact zero_le_one.trans (le_max_right _ _)
  have hρpos : 0 < ρ := by rw [hρDef]; exact lt_min hρ₁pos hρ₂pos
  refine ⟨N, Nw, Np, Cst, ρ, M, C₀, ε₀, e₀, hCst, hM0, hρpos, ?_, ?_, ?_, ?_, hdrop, ?_⟩
  · rw [hρDef]; exact (min_le_left _ _).trans hρ₁le
  · rw [hCDef]; exact hC₀₁.trans (le_max_left _ _)
  · rw [hεDef]; exact lt_min hε₀₁ hε₀₂
  · rw [heDef]; exact lt_min he₀₁ he₀₂
  · intro p terms hterms hmatch x₀ W delta hW hδ hδ1 hx₀ hbox hscales hpole harg hcur hshift x hx hbin
    have hx₁ : x ∈ Metric.ball x₀ (poleCauchyRadius m Np₁ C₀₁ ε₀₁ 0 W 0 delta) :=
      Metric.ball_subset_ball (poleCauchyRadius_joint_le m Np₁ Np C₀₁ C₀ ε₀₁ ε₀ W delta hNp₁ hC₁
        hε₁ hC₀₁ hε₀₁ hW hδ hδ1) hx
    have hx₂ : x ∈ Metric.ball x₀ (poleCauchyRadius m Np₂ C₀₂ ε₀₂ 0 W 0 delta) :=
      Metric.ball_subset_ball (poleCauchyRadius_joint_le m Np₂ Np C₀₂ C₀ ε₀₂ ε₀ W delta hNp₂ hC₂
        hε₂ hC₀₂ hε₀₂ hW hδ hδ1) hx
    have hpole₁ :
        j ≤ X.binNode.val →
          (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt j x₀) ∧
            poleRatioSector (X.poleInverseRadius ν hν)
              ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) ∧
            (X.poleLattices ν hν j).Separated
              ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) delta ∧
            ‖(X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)‖ ≤ W ∧
            ∃ delta' : ℝ, 0 < delta' ∧
              (X.poleLattices ν hν j).Separated
                ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) delta' ∧
              X.detuning ν hν j x₀ ≤ e₀₁ * delta' := by
      intro hjle
      obtain ⟨hreg, hsec, hsep, hratio, delta', hδ', hsep', hdet⟩ := hpole hjle
      exact ⟨hreg, hsec, hsep, hratio, delta', hδ', hsep',
        hdet.trans (mul_le_mul_of_nonneg_right he₁ hδ'.le)⟩
    have hpole₂ :
        j ≤ X.binNode.val →
          (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt j x₀) ∧
            poleRatioSector (X.poleInverseRadius ν hν)
              ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) ∧
            (X.poleLattices ν hν j).Separated
              ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) delta ∧
            ‖(X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)‖ ≤ W ∧
            ∃ delta' : ℝ, 0 < delta' ∧
              (X.poleLattices ν hν j).Separated
                ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j x₀)) delta' ∧
              X.detuning ν hν j x₀ ≤ e₀₂ * delta' := by
      intro hjle
      obtain ⟨hreg, hsec, hsep, hratio, delta', hδ', hsep', hdet⟩ := hpole hjle
      exact ⟨hreg, hsec, hsep, hratio, delta', hδ', hsep',
        hdet.trans (mul_le_mul_of_nonneg_right he₂ hδ'.le)⟩
    have harg₁ : ∀ t, ¬ (X.basePres ν hν).Early j t →
        ‖(X.basePres ν hν).argument t x₀‖ ≤ e₀₁ :=
      fun t ht => (harg t ht).trans he₁
    have harg₂ : ∀ t, ¬ (X.basePres ν hν).Early j t →
        ‖(X.basePres ν hν).argument t x₀‖ ≤ e₀₂ :=
      fun t ht => (harg t ht).trans he₂
    have hcur₁ : ∀ t, (X.basePres ν hν).Current j t →
        ‖(X.basePres ν hν).argument t x₀‖ ≤ ρ₁ * (delta / W) ^ Np₁ / 4 :=
      fun t ht => (hcur t ht).trans
        (current_allowance_le Np₁ Np ρ₁ ρ W delta hNp₁ hρ₁ge hρpos.le hW hδ hδ1)
    have hcur₂ : ∀ t, (X.basePres ν hν).Current j t →
        ‖(X.basePres ν hν).argument t x₀‖ ≤ ρ₂ * (delta / W) ^ Np₂ / 4 :=
      fun t ht => (hcur t ht).trans
        (current_allowance_le Np₂ Np ρ₂ ρ W delta hNp₂ hρ₂ge hρpos.le hW hδ hδ1)
    have hv := hval p terms hterms hmatch x₀ W delta hW hδ hδ1 hx₀ hbox hscales hpole₁ harg₁ hcur₁
      hshift x hx₁ hbin
    have hc := hchild p x₀ W delta hW hδ hδ1 hx₀ hbox hscales hpole₂ harg₂ hcur₂ hshift x hx₂ hbin
    refine ⟨hv.1, hc, ?_⟩
    set S : ℝ := ∑ q ∈ (X.basePres ν hν).droppedPairs j hj α cut N,
      ‖Complex.exp (-((X.basePres ν hν).nodeExponent j hj (q.1 + q.2) : ℂ) *
        flagScales X.baseExtension x ⟨j, hj⟩)‖ with hSeq
    have hS : 0 ≤ S := by
      rw [hSeq]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact hv.2.trans (transition_rhs_le Np₁ Np Nw Cst M₁ M ρ₁ ρ W delta S hNp₁ hρ₁ge hM₁le hCst
      hM0 hρpos hρ₁pos hW hδ hδ1 hS)

end Hilbert16.MixedLayers
