import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.CentralJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.FinalJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.Retest.FormalArray
/-!
# Raw growth on the bands without bins
-/

noncomputable section

set_option maxHeartbeats 1000000

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

private theorem finalRoomGrowth_flagScaleVector_eq_of_equations
    {m k : ℕ} (F : FlagSignature m k) (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) (hfree : ∀ l, Z (F.freeNode l) = X l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) :
    flagScaleVector F B X = Z := by
  classical
  let step := flagScaleStep F B X
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val → (step^[r] 0) i = Z i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        by_cases hfreei : i ∈ Set.range F.freeNode
        · rw [Function.iterate_succ_apply']
          simp only [step, flagScaleStep, dif_pos hfreei]
          obtain ⟨l, hl⟩ := Set.mem_range.mp hfreei
          have hchoose : Classical.choose (Set.mem_range.mp hfreei) = l := by
            apply F.freeNode.injective
            calc
              F.freeNode (Classical.choose (Set.mem_range.mp hfreei)) = i :=
                Classical.choose_spec (Set.mem_range.mp hfreei)
              _ = F.freeNode l := hl.symm
          rw [hchoose, ← hl, hfree l]
        · rw [Function.iterate_succ_apply']
          simp only [step, flagScaleStep, dif_neg hfreei]
          have hsum : (∑ j, (F.coefficient i j : ℂ) * (step^[r] 0) j) =
              ∑ j, (F.coefficient i j : ℂ) * Z j := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient i j = 0
            · simp [hzero]
            · have hij : i < j := by
                by_contra hnot
                have hji : j ≤ i := le_of_not_gt hnot
                exact hzero (F.triangular i j hji)
              rw [ih j (by omega)]
          rw [hsum]
          exact (hdep i hfreei).symm
  unfold flagScaleVector
  funext i
  exact hiterate m i (by omega)

private theorem finalRoomGrowth_eventually_poly_le_exp (C : ℝ) (P : ℕ) :
    ∀ᶠ y : ℝ in atTop, C * (1 + y) ^ P ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ P * Real.exp (-(1 + y))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|C| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0] with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ P := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have hkey : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) ≤ Real.exp y := by
    have h := hy
    rw [e1] at h
    rw [Real.exp_neg y] at h
    have hmul := mul_le_mul_of_nonneg_right h.le hexp.le
    have heq :
        (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) *
          Real.exp y = (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) := by
      field_simp
    rw [heq] at hmul
    linarith
  have hC : C * (1 + y) ^ P ≤ |C| * (1 + y) ^ P :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hpos
  have hCeq : |C| * (1 + y) ^ P =
      (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) := by
    rw [show |C| * Real.exp 1 * ((1 + y) ^ P * Real.exp (-1)) =
      |C| * (1 + y) ^ P * (Real.exp 1 * Real.exp (-1)) by ring, ← Real.exp_add]
    simp
  have hle : (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) ≤
      (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc
    C * (1 + y) ^ P ≤ |C| * (1 + y) ^ P := hC
    _ = (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) := hCeq
    _ ≤ (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) := hle
    _ ≤ Real.exp y := hkey

private theorem finalRoomGrowth_exists_log_absorb (A c P : ℝ) (hP : 0 < P) :
    ∃ T₀ K₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ K₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G → A + c * L ≤ K₀ * G := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1
    (finalRoomGrowth_eventually_poly_le_exp P 6)
  let T₀ : ℝ := max 1 (max 0 L₀)
  let K₀ : ℝ := |A| + |c|
  refine ⟨T₀, K₀, ?_, ?_, ?_⟩
  · dsimp [T₀]
    exact le_max_left _ _
  · dsimp [K₀]
    positivity
  · intro L G s hTL hs hbuffer
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hTL
    have hL₀' : L₀ ≤ L :=
      (le_max_right 0 L₀).trans ((le_max_right 1 (max 0 L₀)).trans hTL)
    have hpoly := hL₀ L hL₀'
    have hpow : L ^ 6 ≤ (1 + L) ^ 6 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hpolyL : P * L ^ 6 ≤ Real.exp L :=
      (mul_le_mul_of_nonneg_left hpow hP.le).trans hpoly
    have hLfloor : L ≤ Real.exp L / (P * L ^ 5) := by
      rw [le_div_iff₀ (mul_pos hP (by positivity))]
      calc
        L * (P * L ^ 5) = P * L ^ 6 := by ring
        _ ≤ Real.exp L := hpolyL
    have hrpow : Real.rpow L (s + 1) ≤ L ^ 5 := by
      calc
        Real.rpow L (s + 1) ≤ Real.rpow L 5 :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = L ^ 5 := Real.rpow_natCast L 5
    have hdenOld : 0 < P * Real.rpow L (s + 1) :=
      mul_pos hP (Real.rpow_pos_of_pos (by linarith) _)
    have hdenLe : P * Real.rpow L (s + 1) ≤ P * L ^ 5 :=
      mul_le_mul_of_nonneg_left hrpow hP.le
    have hfrac : Real.exp L / (P * L ^ 5) ≤
        Real.exp L / (P * Real.rpow L (s + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hdenOld hdenLe
    have hLG : L ≤ G := hLfloor.trans (hfrac.trans hbuffer)
    have hG1 : 1 ≤ G := hL1.trans hLG
    have hlinear : A + c * L ≤ |A| + |c| * L :=
      add_le_add (le_abs_self A) (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith))
    have hparts : |A| + |c| * L ≤ |A| * G + |c| * G := by
      have hA : |A| ≤ |A| * G := by
        calc
          |A| = |A| * 1 := by ring
          _ ≤ |A| * G := mul_le_mul_of_nonneg_left hG1 (abs_nonneg A)
      have hc : |c| * L ≤ |c| * G := mul_le_mul_of_nonneg_left hLG (abs_nonneg c)
      linarith
    calc
      A + c * L ≤ |A| + |c| * L := hlinear
      _ ≤ |A| * G + |c| * G := hparts
      _ = K₀ * G := by dsimp [K₀]; ring

private theorem finalRoomGrowth_complexIndependentJet_const_zero {d : ℕ}
    (word' : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word' (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction word' with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨j, imag⟩ := hd
      funext x
      change fderiv ℝ (complexIndependentJet tl (fun _ => (0 : ℂ))) x _ = 0
      rw [ih]
      change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
      rw [fderiv_const_apply]
      rfl

private theorem finalRoomGrowth_liftedEvaluationJet_cast {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

private theorem finalRoomGrowth_ball_mono {d q : ℕ} (f : ComplexSpace d → ℂ)
    (x₀ : ComplexSpace d) (C₁ C₂ ε₁ ε₂ M₁ M₂ c₁ c₂ W s : ℝ)
    (hC : C₁ ≤ C₂) (hε : ε₂ ≤ ε₁) (hM : M₁ ≤ M₂) (hM₁ : 0 ≤ M₁)
    (hc : c₁ ≤ c₂)
    (hC₁ : 1 ≤ C₁) (hε₁ : 0 < ε₁) (hc₁ : 0 ≤ c₁) (hW : 1 ≤ W) (hs : 0 ≤ s) :
    AnalyticOnNhd ℂ f (Metric.ball x₀ (ε₁ * Real.exp (-(c₁ * s)) / (C₁ * W) ^ (q + 1))) →
    (∀ x ∈ Metric.ball x₀ (ε₁ * Real.exp (-(c₁ * s)) / (C₁ * W) ^ (q + 1)),
      ‖f x‖ ≤ M₁ * Real.exp (c₁ * s)) →
    AnalyticOnNhd ℂ f (Metric.ball x₀ (ε₂ * Real.exp (-(c₂ * s)) / (C₂ * W) ^ (q + 1))) ∧
    (∀ x ∈ Metric.ball x₀ (ε₂ * Real.exp (-(c₂ * s)) / (C₂ * W) ^ (q + 1)),
      ‖f x‖ ≤ M₂ * Real.exp (c₂ * s)) := by
  intro hana hbnd
  have hC₂ : 0 < C₂ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hC₁) hC
  have hWpos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hden₁ : 0 < (C₁ * W) ^ (q + 1) := by positivity
  have hden₂ : 0 < (C₂ * W) ^ (q + 1) := by positivity
  have hden : (C₁ * W) ^ (q + 1) ≤ (C₂ * W) ^ (q + 1) := by
    apply pow_le_pow_left₀ (by positivity) _ _
    exact mul_le_mul_of_nonneg_right hC hWpos.le
  have hnumExp : Real.exp (-(c₂ * s)) ≤ Real.exp (-(c₁ * s)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hc hs])
  have hnum : ε₂ * Real.exp (-(c₂ * s)) ≤ ε₁ * Real.exp (-(c₁ * s)) := by
    calc
      ε₂ * Real.exp (-(c₂ * s)) ≤ ε₁ * Real.exp (-(c₂ * s)) :=
        mul_le_mul_of_nonneg_right hε (Real.exp_nonneg _)
      _ ≤ ε₁ * Real.exp (-(c₁ * s)) :=
        mul_le_mul_of_nonneg_left hnumExp (le_of_lt hε₁)
  have hr : ε₂ * Real.exp (-(c₂ * s)) / (C₂ * W) ^ (q + 1) ≤
      ε₁ * Real.exp (-(c₁ * s)) / (C₁ * W) ^ (q + 1) := by
    calc
      _ ≤ ε₁ * Real.exp (-(c₁ * s)) / (C₂ * W) ^ (q + 1) :=
        div_le_div_of_nonneg_right hnum hden₂.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden₁ hden
  constructor
  · intro x hx
    exact hana x ((Metric.ball_subset_ball hr) hx)
  · intro x hx
    have hb := hbnd x ((Metric.ball_subset_ball hr) hx)
    have hexp : Real.exp (c₁ * s) ≤ Real.exp (c₂ * s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hs)
    have hM₂ : 0 ≤ M₂ := le_trans hM₁ hM
    exact hb.trans (mul_le_mul hM hexp (Real.exp_nonneg _) hM₂)

private theorem finalRoomGrowth_label_eq {m : ℕ} {sign sign' : Bool}
    {j j' : Fin m} {α : Space j.val} {β : Space j'.val}
    (h : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) = (sign', ⟨j'.castSucc, β⟩)) :
    sign = sign' ∧ j = j' ∧ HEq α β := by
  have hs := congrArg Prod.fst h
  have hp := congrArg Prod.snd h
  have hj : j = j' := by
    apply Fin.ext
    have hv := congrArg (fun ℓ : PacketLabel m => ℓ.1.val) hp
    simpa using hv
  have ha : HEq α β := by
    cases hj
    have hp' : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨j.castSucc, β⟩ := by
      simpa using hp
    cases hp'
    exact HEq.rfl
  exact ⟨hs, hj, ha⟩

private theorem finalRoomGrowth_uniform_ball (X : MixedWeightedChart word A)
    (array : PairedArray m n b) :
    ∀ (labels : List (Bool × PacketLabel m)),
      ∃ (C₀ ε₀ M c : ℝ), 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧
        ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
          (sign, ⟨j.castSucc, α⟩) ∈ labels → X.LabelFinal array sign j α →
          (hν : 0 ≤ X.charge α) →
          ∀ (W s : ℝ), 1 ≤ W → 0 ≤ s →
            ∀ x₀ ∈ (X.rawPres (X.charge α) hν true (X.finalBin α)).extractDomain j.val,
              (∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
              (∀ l, j ≤ l → |(flagScales X.baseExtension x₀ l).re| ≤ s) →
              AnalyticOnNhd ℂ
                ((X.rawPres (X.charge α) hν true (X.finalBin α)).extract j.val j.isLt.le α)
                (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
              ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
                ‖(X.rawPres (X.charge α) hν true (X.finalBin α)).extract j.val j.isLt.le α x‖ ≤
                  M * Real.exp (c * s) := by
  intro labels
  induction labels with
  | nil =>
      refine ⟨1, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      intro sign j α hl hp hν W s hW hs x₀ hx₀ hscalesW hscalesRe
      simp at hl
  | cons q qs ih =>
      obtain ⟨Ctail, etail, Mtail, ctail, hCtail, hetail, hMtail, hctail, htail⟩ := ih
      rcases q with ⟨sgn, ⟨p, β⟩⟩
      let q₀ : Bool × PacketLabel m := (sgn, ⟨p, β⟩)
      by_cases hpval : p.val < m
      · let j₀ : Fin m := ⟨p.val, hpval⟩
        have hlabel : q₀ = (sgn, ⟨j₀.castSucc, β⟩) := by
          have hp : p = j₀.castSucc := Fin.ext rfl
          cases hp
          rfl
        by_cases hfinal : X.LabelFinal array sgn j₀ β
        · by_cases hν : 0 ≤ X.charge β
          · obtain ⟨Chead, ehead, Mhead, chead, hChead, hehead, hMhead, hchead, hball⟩ :=
              X.final_ball j₀ β hfinal.2.2.2 hν
            refine ⟨max Chead Ctail, min ehead etail, max Mhead Mtail, max chead ctail,
              le_trans hChead (le_max_left _ _), lt_min hehead hetail,
              le_trans hMhead (le_max_left _ _), le_trans hchead (le_max_left _ _), ?_⟩
            intro sign j α hl hp hν' W s hW hs x₀ hx₀ hscalesW hscalesRe
            have hl' : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ q₀ :: qs := hl
            rcases List.mem_cons.mp hl' with hhead | htail'
            · have hhead' : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) =
                  (sgn, ⟨j₀.castSucc, β⟩) := hhead.trans hlabel
              rcases finalRoomGrowth_label_eq hhead' with ⟨hsign, hj, hα⟩
              cases hsign
              cases hj
              cases hα
              have hlocal := hball W s hW hs x₀ hx₀ hscalesW hscalesRe
              exact finalRoomGrowth_ball_mono (q := m)
                ((X.rawPres (X.charge β) hν true (X.finalBin β)).extract j₀.val j₀.isLt.le β)
                x₀ Chead (max Chead Ctail) ehead (min ehead etail) Mhead (max Mhead Mtail)
                chead (max chead ctail) W s
                (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) hMhead (le_max_left _ _)
                hChead hehead hchead hW hs hlocal.1 hlocal.2
            · have hlocal := htail sign j α htail' hp hν' W s hW hs x₀ hx₀ hscalesW hscalesRe
              exact finalRoomGrowth_ball_mono (q := m)
                ((X.rawPres (X.charge α) hν' true (X.finalBin α)).extract j.val j.isLt.le α)
                x₀ Ctail (max Chead Ctail) etail (min ehead etail) Mtail (max Mhead Mtail)
                ctail (max chead ctail) W s
                (le_max_right _ _) (min_le_right _ _) (le_max_right _ _) hMtail (le_max_right _ _)
                hCtail hetail hctail hW hs hlocal.1 hlocal.2
          · refine ⟨Ctail, etail, Mtail, ctail, hCtail, hetail, hMtail, hctail, ?_⟩
            intro sign j α hl hp hν' W s hW hs x₀ hx₀ hscalesW hscalesRe
            have hl' : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ q₀ :: qs := hl
            rcases List.mem_cons.mp hl' with hhead | htail'
            · have hhead' : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) =
                  (sgn, ⟨j₀.castSucc, β⟩) := hhead.trans hlabel
              rcases finalRoomGrowth_label_eq hhead' with ⟨hsign, hj, hα⟩
              cases hsign
              cases hj
              cases hα
              exact (False.elim (hν hν'))
            · exact htail sign j α htail' hp hν' W s hW hs x₀ hx₀ hscalesW hscalesRe
        · refine ⟨Ctail, etail, Mtail, ctail, hCtail, hetail, hMtail, hctail, ?_⟩
          intro sign j α hl hp hν' W s hW hs x₀ hx₀ hscalesW hscalesRe
          have hl' : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ q₀ :: qs := hl
          rcases List.mem_cons.mp hl' with hhead | htail'
          · have hhead' : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) =
                (sgn, ⟨j₀.castSucc, β⟩) := hhead.trans hlabel
            rcases finalRoomGrowth_label_eq hhead' with ⟨hsign, hj, hα⟩
            cases hsign
            cases hj
            cases hα
            exact (False.elim (hfinal hp))
          · exact htail sign j α htail' hp hν' W s hW hs x₀ hx₀ hscalesW hscalesRe
      · refine ⟨Ctail, etail, Mtail, ctail, hCtail, hetail, hMtail, hctail, ?_⟩
        intro sign j α hl hp hν W s hW hs x₀ hx₀ hscalesW hscalesRe
        have hl' : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ q₀ :: qs := hl
        rcases List.mem_cons.mp hl' with hhead | htail'
        · have hidx : j.val = p.val := by
            have heq := congrArg (fun z : Bool × PacketLabel m => z.2.1.val) hhead
            simpa using heq
          have hpval' : p.val < m := by omega
          exact (False.elim (hpval hpval'))
        · exact htail sign j α htail' hp hν W s hW hs x₀ hx₀ hscalesW hscalesRe

/- Proof sketch. For each requested final label, the raw definition is the holomorphic lift of its final-bin extraction
(and is zero for negative charge). The test input therefore lies in that extraction domain, where `final_ball` gives the
small-ball bound. Maximize its constants over the finite request, then use Cauchy estimates; the inward band buffer absorbs
the affine logarithmic cost. -/
/-- On the bands without bins the raw jets of a re-evaluated weighted charge chart grow on whole bands below their sides.
Source: `08-mixed.tex:1138–1225`; `07-regular.tex:528–557`. -/
theorem MixedWeightedChart.finalRoomGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i)) :
    RawRoomGrowthOn T E' (X.LabelFinal array) := by
  let Rw := (X.plan array R').working
  obtain ⟨Cball, εball, Mball, cball, hCball, hεball, hMball, hcball, hfinalBall⟩ :=
    finalRoomGrowth_uniform_ball X array (requestedMainLabels Rw).toList
  let ε : ℝ := min 1 εball
  have hε : 0 < ε := lt_min zero_lt_one hεball
  have hεle : ε ≤ 1 := min_le_left _ _
  have hεball' : ε ≤ εball := min_le_right _ _
  let M₁ : ℝ := max 1 Mball
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁
  have hMball' : Mball ≤ M₁ := le_max_right _ _
  have hm : 0 < m := X.nodes_pos
  let nmax : ℕ := Rw.derivatives.sup List.length
  obtain ⟨T₀, Kabs, hT₀, hKabs, habsorb⟩ :=
    finalRoomGrowth_exists_log_absorb
      (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
        (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cball + 1)))
      ((nmax : ℝ) * ((m : ℝ) + 1)) T.commonBound T.commonBound_positive
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  let last : Fin m := ⟨m - 1, by omega⟩
  let H₀ : RateThreshold m := ⟨
    (T.threshold.comparisons.map (fun e => (e.1, max e.2 0)) ++
      (List.finRange m).map (fun j => (.logarithm j, T₀))) ++
      [(.logarithm last, Real.exp U)]⟩
  have hH₀ : ∀ e ∈ H₀.comparisons,
      ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
      (List.finRange m).map (fun j => (.logarithm j, T₀))) ++
      [(.logarithm last, Real.exp U)] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
        exact ⟨t, ht, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
        exact ⟨t, ht, hte.symm⟩
    · simp only [List.mem_singleton] at he
      subst e
      obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, hte.symm⟩
  let K₀ : ℝ := Kabs + cball + (nmax : ℝ) * cball
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  refine ⟨K₀, H₀, hK₀, hH₀, ?_⟩
  intro i sign j α hl hp word' hword z hz admitted hready
  let T' := T.test i
  have hzRoom : z ∈ (T'.geometry.room sign j).domain :=
    BandRoom.belowSide_subset_domain (T'.geometry.room sign j) hz
  rcases hp with ⟨hj0, hnotabsent, hlead, hbin⟩
  have hidx : j.castSucc ≠ 0 := by
    intro h
    apply hj0
    have hv := congrArg Fin.val h
    simpa using hv
  have hnotterm : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m :=
    ne_of_lt (Fin.castSucc_lt_last j)
  have hpathStart : T'.path.start < z.re := by
    have hzstart := hzRoom.1
    rw [T'.geometry.common_start] at hzstart
    exact lt_of_le_of_lt T'.geometry.path_start hzstart
  have hlastEq : T'.path.smallestNode = last := by
    apply Fin.ext
    have hlast := T'.path.smallest_last
    simp only [last]
    omega
  have hreadyLast : Real.exp U ≤ T'.path.referenceLog last z.re := by
    have h := hready (.logarithm last, Real.exp U) (by
      change (.logarithm last, Real.exp U) ∈
        (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
          (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
          [(.logarithm last, Real.exp U)]
      apply List.mem_append_right
      simp)
    change Real.exp U ≤ T'.path.referenceLog last z.re at h
    exact h
  have hzU : U ≤ z.re := by
    rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr : T'.geometry.error.value z.re ≤ 1 := by
    exact (T.geometry_error_le_of_mem_room hzRoom).trans (hU z.re hzU).le
  have hLj : 1 < T'.path.referenceLog j z.re :=
    T'.geometry.reference_positive sign j j z.re hzRoom.1
  have hLnonneg : 0 ≤ T'.path.referenceLog j z.re := by linarith
  have hLjready : T₀ ≤ T'.path.referenceLog j z.re := by
    have h := hready (.logarithm j, T₀) (by
      change (.logarithm j, T₀) ∈
        (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
          (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
          [(.logarithm last, Real.exp U)]
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    change T₀ ≤ T'.path.referenceLog j z.re at h
    exact h
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hzseed : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ :=
    by rwa [← (hE i).domain]
  have hrawabsent : ¬ labelAbsent (X.jet array).tree sign ⟨j.castSucc, α⟩ := hnotabsent
  have hleadval : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ X.lead.val :=
    not_le_of_gt hlead
  have hbinval : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val < X.binLimit :=
    Nat.not_lt.mpr hbin
  have hfinalMembership : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ (requestedMainLabels Rw).toList := by
    exact Finset.mem_toList.mpr (mem_requestedMainLabels.mpr hl)
  have hpFinal : X.LabelFinal array sign j α := ⟨hj0, hnotabsent, hlead, hbin⟩
  have hbuffer : Real.exp (T'.path.referenceLog j z.re) /
      (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1)) ≤ ((T'.geometry.determination sign j).scale j z).re := by
    have hsum : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
        ((T'.geometry.determination sign j).scale l z).re := by
      apply Finset.sum_nonneg
      intro l hl'
      have hjl : j < l := (Finset.mem_filter.mp hl').2
      have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl) hzRoom
      have hposlog := T'.geometry.reference_positive sign j l z.re hzRoom.1
      have hpos : 0 < Real.exp (T'.path.referenceLog l z.re) /
          (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower := by positivity
      exact (lt_of_lt_of_le
        (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)) hret).le
    have hpow : 0 < Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1) := Real.rpow_pos_of_pos (by linarith) _
    have hdenOld : 0 < T'.geometry.constant *
        Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1) :=
      mul_pos T'.geometry.constant_positive hpow
    have hdenLe := mul_le_mul_of_nonneg_right (T.geometry_bound i) hpow.le
    have hfrac : Real.exp (T'.path.referenceLog j z.re) /
        (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
          (T'.geometry.sidePower + 1)) ≤
        Real.exp (T'.path.referenceLog j z.re) /
          (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
            (T'.geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hdenOld hdenLe
    have hinward := T'.geometry.inward_buffer sign j z hzRoom hz.2
    rw [FreePath.scale] at hinward
    have hleft : 0 ≤ T'.geometry.sideWeight *
        ∑ l ∈ Finset.univ.filter (j < ·),
          ((T'.geometry.determination sign j).scale l z).re :=
      mul_nonneg T'.geometry.sideWeight_positive.le hsum
    have hpartial : Real.exp (T'.path.referenceLog j z.re) /
        (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
          (T'.geometry.sidePower + 1)) ≤
        ((T'.geometry.determination sign j).scale j z).re := by
      calc
        _ ≤ T'.geometry.sideWeight *
            ∑ l ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale l z).re +
            Real.exp (T'.path.referenceLog j z.re) /
              (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
                (T'.geometry.sidePower + 1)) := le_add_of_nonneg_left hleft
        _ ≤ ((T'.geometry.determination sign j).scale j z).re := hinward
    exact hfrac.trans hpartial
  have hscalePos : 0 < ((T'.geometry.determination sign j).scale j z).re := by
    have hLpos : 0 < T'.path.referenceLog j z.re := by linarith
    have hden : 0 < T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1) :=
      mul_pos T.commonBound_positive (Real.rpow_pos_of_pos hLpos _)
    exact lt_of_lt_of_le (div_pos (Real.exp_pos _) hden) hbuffer
  classical
  by_cases hν : 0 ≤ X.charge α
  · let P := X.rawPres (X.charge α) hν true (X.finalBin α)
    let f : ComplexSpace (n + k) → ℂ := P.extract j.val j.isLt.le α
    have hanalytic : AnalyticOnNhd ℂ f (P.extractDomain j.val) := by
      intro y hy
      let Wy : ℝ := 1 + ∑ l : Fin m, ‖flagScales X.baseExtension y l‖
      let sy : ℝ := 1 + ∑ l : Fin m, |(flagScales X.baseExtension y l).re|
      have hsumW : 0 ≤ ∑ l : Fin m, ‖flagScales X.baseExtension y l‖ :=
        Finset.sum_nonneg fun l _ => norm_nonneg _
      have hsumS : 0 ≤ ∑ l : Fin m, |(flagScales X.baseExtension y l).re| :=
        Finset.sum_nonneg fun l _ => abs_nonneg _
      have hWy : 1 ≤ Wy := by dsimp [Wy]; linarith
      have hsy : 0 ≤ sy := by dsimp [sy]; linarith
      have hscalesW : ∀ l, j ≤ l → ‖flagScales X.baseExtension y l‖ ≤ Wy := by
        intro l _
        have hle : ‖flagScales X.baseExtension y l‖ ≤
            ∑ q : Fin m, ‖flagScales X.baseExtension y q‖ :=
          Finset.single_le_sum (f := fun q => ‖flagScales X.baseExtension y q‖)
            (fun q _ => norm_nonneg _) (Finset.mem_univ l)
        dsimp [Wy]
        linarith
      have hscalesRe : ∀ l, j ≤ l → |(flagScales X.baseExtension y l).re| ≤ sy := by
        intro l _
        have hle : |(flagScales X.baseExtension y l).re| ≤
            ∑ q : Fin m, |(flagScales X.baseExtension y q).re| :=
          Finset.single_le_sum (f := fun q => |(flagScales X.baseExtension y q).re|)
            (fun q _ => abs_nonneg _) (Finset.mem_univ l)
        dsimp [sy]
        linarith
      have hball := hfinalBall sign j α hfinalMembership hpFinal hν Wy sy hWy hsy y hy
        hscalesW hscalesRe
      have hradius : 0 < εball * Real.exp (-(cball * sy)) / (Cball * Wy) ^ (m + 1) := by
        apply div_pos
        · exact mul_pos hεball (Real.exp_pos _)
        · positivity
      exact hball.1 y (Metric.mem_ball_self hradius)
    let g : LiftedFunction (FlagLift F) (n + k) :=
      ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k) (P.extractDomain j.val) f
        (P.isOpen_extractDomain j.val) hanalytic
    have hraw : ((X.jet array).toCore X.nodes_pos).raw sign ⟨j.castSucc, α⟩ = g := by
      change mixedRaw X.centralLifted (X.jet array).tree X.prefixRaw sign ⟨j.castSucc, α⟩ = _
      unfold mixedRaw
      rw [if_neg hidx, if_neg hrawabsent, dif_neg hnotterm]
      unfold MixedWeightedChart.prefixRaw
      rw [if_neg hleadval, dif_pos hν, if_neg hbinval]
      rfl
    let seedFinal : LiftedEvaluation g ((seed i).domain sign ⟨j.castSucc, α⟩) T'.input :=
      hraw ▸ (seed i).raw sign ⟨j.castSucc, α⟩
    have hjetCast : seedFinal.jet = ((seed i).raw sign ⟨j.castSucc, α⟩).jet :=
      finalRoomGrowth_liftedEvaluationJet_cast hraw ((seed i).raw sign ⟨j.castSucc, α⟩)
    obtain ⟨V, rRep, hVopen, hzV, htag, hrep⟩ := seedFinal.locally_represented z hzseed
    have hrepAt := hrep z ⟨hzV, hzseed⟩
    have hxextract : x₀ ∈ P.extractDomain j.val := by
      simpa [g, P, ExactZeroCharts.holomorphicLiftedFunction, x₀] using hrepAt.1
    have hvalue : g.value rRep = f := by
      rfl
    have hjetId : ∀ w,
        ((E' i).raw sign ⟨j.castSucc, α⟩).jet w z =
          complexIndependentJet w f x₀ := by
      intro w
      calc
        ((E' i).raw sign ⟨j.castSucc, α⟩).jet w z =
            ((seed i).raw sign ⟨j.castSucc, α⟩).jet w z :=
              (hE i).raw_jet sign ⟨j.castSucc, α⟩ w z hzseed
        _ = seedFinal.jet w z := by rw [hjetCast]
        _ = complexIndependentJet w f x₀ := by
          have h := hrepAt.2 w
          rw [hvalue] at h
          simpa [x₀] using h
    have hOrdEq : complexOrdinaryPart x₀ = T'.ordinary.value z := by
      funext q
      simp [x₀, PacketTest.input, complexOrdinaryPart, Fin.append_left]
    have hOrdDomain : T'.ordinary.value z ∈ X.extension.domain := by
      have hdom := P.ordinaryDomain_chart hxextract.1
      simpa [x₀, hOrdEq] using hdom
    have hOrdRoom : z ∈ T'.ordinary.domain :=
      (T'.room_ordinary_range hzRoom).1
    have hPre : z ∈ chartPreimage T' X.extension.domain := ⟨hOrdRoom, hOrdDomain⟩
    have hbg : ∀ l, (T'.geometry.determination sign j).background z l =
        X.extension.background (T'.ordinary.value z) l := by
      intro l
      have h0 := (E' i).background_identity sign j l z hzRoom
      have h1 := (hE i).background_jet sign j l [] z hPre
      have h1' := h1
      simp only [complexIndependentJet] at h1'
      have hOrdEq' : complexOrdinaryPart ((T.test i).input z) =
          (T.test i).ordinary.value z := by
        simpa [T'] using hOrdEq
      rw [hOrdEq'] at h1'
      calc
        (T'.geometry.determination sign j).background z l =
            ((E' i).background sign j l).jet [] z := h0.symm
        _ = X.extension.background (T'.ordinary.value z) l := h1'
    have hscaleEqSelf : ∀ l, flagScales X.baseExtension x₀ l =
        (T'.geometry.determination sign j).scale l z := by
      intro l
      let Z : Fin m → ℂ := fun q => (T'.geometry.determination sign j).scale q z
      have hzDet := T'.geometry.domain_inside sign j hzRoom
      have hfree : ∀ q, Z (F.freeNode q) = complexFreePart x₀ q := by
        intro q
        dsimp [Z, BandDetermination.scale]
        rw [(T'.geometry.determination sign j).free_identity z hzDet q]
        simp [x₀, PacketTest.input, complexFreePart]
      have hdep : ∀ q, q ∉ Set.range F.freeNode →
          Z q = Complex.exp (∑ r, (F.coefficient q r : ℂ) * Z r +
            (X.baseExtension.background (T'.ordinary.value z)) q) := by
        intro q hfreeq
        have hbgBase : (T'.geometry.determination sign j).background z q =
            X.baseExtension.background (T'.ordinary.value z) q := by
          simpa [MixedWeightedChart.extension, FlagChartExtension.restrict] using hbg q
        dsimp [Z, BandDetermination.scale]
        rw [(T'.geometry.determination sign j).dependency_identity z hzDet q hfreeq,
          hbgBase]
      have hfix := finalRoomGrowth_flagScaleVector_eq_of_equations F
        (X.baseExtension.background (T'.ordinary.value z)) (complexFreePart x₀) Z hfree hdep
      change flagScaleVector F (X.baseExtension.background (complexOrdinaryPart x₀))
        (complexFreePart x₀) l = Z l
      rw [hOrdEq]
      exact congrFun hfix l
    have hscales : ∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤
        Real.exp (T'.path.referenceLog j z.re + 1) := by
      intro l hjl
      have hgap : 0 ≤ T'.path.referenceLog j z.re - T'.path.referenceLog l z.re := by
        by_cases heq : j = l
        · subst l
          simp
        · have hltval : j.val < l.val := by
            have hleval := Fin.le_def.mp hjl
            have hneval : j.val ≠ l.val := fun h => heq (Fin.ext h)
            omega
          have hlt : j < l := Fin.lt_def.mpr hltval
          obtain ⟨e, he, heq⟩ := T.gap_comparisons j l hlt
          have hmem : (e.1, max e.2 0) ∈ H₀.comparisons := by
            change (e.1, max e.2 0) ∈
              (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
                (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
                [(.logarithm last, Real.exp U)]
            exact List.mem_append_left _
              (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
          have h := hready (e.1, max e.2 0) hmem
          change max e.2 0 ≤ e.1.eval T'.path z.re at h
          rw [heq] at h
          change max e.2 0 ≤ T'.path.referenceLog j z.re +
            (-1) * T'.path.referenceLog l z.re at h
          have hzero : 0 ≤ max e.2 0 := le_max_right _ _
          linarith
      rw [hscaleEqSelf l, BandDetermination.scale, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hangular := T'.geometry.angular_real sign j l z hjl hzRoom
      have hlogupper : ((T'.geometry.determination sign j).logarithm l z).re ≤
          T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
        have := (abs_le.mp hangular).2
        linarith
      have hgap' : T'.path.referenceLog l z.re ≤ T'.path.referenceLog j z.re := by linarith
      have hscaleupper : ((T'.geometry.determination sign j).logarithm l z).re ≤
          T'.path.referenceLog j z.re + 1 := by linarith
      exact hscaleupper
    have hscalesRe : ∀ l, j ≤ l →
        |(flagScales X.baseExtension x₀ l).re| ≤ ((T'.geometry.determination sign j).scale j z).re := by
      intro l hjl
      rw [hscaleEqSelf l]
      by_cases heq : j = l
      · subst l
        rw [abs_of_pos hscalePos]
      · have hltval : j.val < l.val := by
          have hleval := Fin.le_def.mp hjl
          have hneval : j.val ≠ l.val := fun h => heq (Fin.ext h)
          omega
        have hlt : j < l := Fin.lt_def.mpr hltval
        have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hlt) hzRoom
        have hposlog := T'.geometry.reference_positive sign j l z.re hzRoom.1
        have hscalePosLater : 0 < ((T'.geometry.determination sign j).scale l z).re := by
          have hnum : 0 < Real.exp (T'.path.referenceLog l z.re) := Real.exp_pos _
          have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
            pow_pos (by linarith) _
          exact lt_of_lt_of_le (div_pos hnum hden) hret
        have hsum : 0 ≤ ∑ q ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale q z).re := by
          apply Finset.sum_nonneg
          intro q hq
          have hjq : j < q := (Finset.mem_filter.mp hq).2
          have hretq := T'.geometry.retained_buffer sign j q z (le_of_lt hjq) hzRoom
          have hposlogq := T'.geometry.reference_positive sign j q z.re hzRoom.1
          have hqpos : 0 < Real.exp (T'.path.referenceLog q z.re) /
              (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower := by positivity
          exact (lt_of_lt_of_le (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)) hretq).le
        have hmem : l ∈ Finset.univ.filter (j < ·) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hleSum : ((T'.geometry.determination sign j).scale l z).re ≤
            ∑ q ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale q z).re :=
          Finset.single_le_sum (fun q hq => by
            have hjq : j < q := (Finset.mem_filter.mp hq).2
            have hretq := T'.geometry.retained_buffer sign j q z (le_of_lt hjq) hzRoom
            have hposlogq := T'.geometry.reference_positive sign j q z.re hzRoom.1
            exact (lt_of_lt_of_le (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)) hretq).le)
            hmem
        have hinward := T'.geometry.inward_buffer sign j z hzRoom hz.2
        rw [FreePath.scale] at hinward
        have hside : 1 ≤ T'.geometry.sideWeight := le_trans (by norm_num) T'.geometry.sideWeight_large
        have hsumle : ∑ q ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale q z).re ≤
            T'.geometry.sideWeight *
              ∑ q ∈ Finset.univ.filter (j < ·),
                ((T'.geometry.determination sign j).scale q z).re := by
          exact le_mul_of_one_le_left hsum hside
        have hscaleLe := hinward
        have hmarginNonneg : 0 ≤ Real.exp (T'.path.referenceLog j z.re) /
            (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
              (T'.geometry.sidePower + 1)) := by
          have hLpos : 0 < T'.path.referenceLog j z.re := by linarith
          have hden : 0 < T'.geometry.constant *
              Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1) :=
            mul_pos T'.geometry.constant_positive (Real.rpow_pos_of_pos hLpos _)
          exact div_nonneg (Real.exp_nonneg _) hden.le
        have htarget : ((T'.geometry.determination sign j).scale l z).re ≤
            ((T'.geometry.determination sign j).scale j z).re := by
          calc
            _ ≤ ∑ q ∈ Finset.univ.filter (j < ·),
                  ((T'.geometry.determination sign j).scale q z).re := hleSum
            _ ≤ T'.geometry.sideWeight *
                  ∑ q ∈ Finset.univ.filter (j < ·),
                    ((T'.geometry.determination sign j).scale q z).re := hsumle
            _ ≤ _ := by linarith
        rw [abs_of_pos hscalePosLater]
        exact htarget
    let W : ℝ := Real.exp (T'.path.referenceLog j z.re + 1)
    let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
    have hW : 1 ≤ W := by
      dsimp [W]
      have h' : Real.exp 0 ≤ Real.exp (T'.path.referenceLog j z.re + 1) :=
        Real.exp_le_exp.mpr (by linarith)
      simpa using h'
    have hs : 0 ≤ s := le_of_lt hscalePos
    have hscalesW : ∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W := by
      intro l hjl
      simpa [W] using hscales l hjl
    have hball := hfinalBall sign j α hfinalMembership (⟨hj0, hnotabsent, hlead, hbin⟩) hν W s hW hs x₀ hxextract hscalesW hscalesRe
    let r : ℝ := ε * Real.exp (-(cball * s)) / (Cball * W) ^ (m + 1)
    have hr : 0 < r := by
      dsimp [r]
      positivity
    have hrle : r ≤ εball * Real.exp (-(cball * s)) / (Cball * W) ^ (m + 1) := by
      dsimp [r]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hεball' (Real.exp_nonneg _)) (by positivity)
    have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ r) := by
      intro x hx
      exact hball.1 x ((Metric.ball_subset_ball hrle) hx)
    have hbnd : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M₁ * Real.exp (cball * s) := by
      intro x hx
      have hb := hball.2 x ((Metric.ball_subset_ball hrle) hx)
      exact hb.trans (mul_le_mul_of_nonneg_right hMball' (Real.exp_nonneg _))
    let N : ℝ := word'.length
    let δ : ℝ := r / (N + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hN1 : 0 < N + 1 := by dsimp [N]; positivity
    have hNle : N ≤ (nmax : ℝ) := by
      have hwordle : word'.length ≤ Rw.derivatives.sup List.length := Finset.le_sup hword
      change (word'.length : ℝ) ≤ (nmax : ℝ)
      exact_mod_cast hwordle
    have hdelta_lt : N * δ < r := by
      dsimp [δ]
      have hfrac : N / (N + 1) < 1 := (div_lt_one hN1).2 (by linarith)
      have hmultiply := mul_lt_mul_of_pos_left hfrac hr
      convert hmultiply using 1 <;> ring
    have hcenter : x₀ ∈ Metric.ball x₀ (r - N * δ) := by
      apply Metric.mem_ball.mpr
      simpa [dist_self] using (sub_pos.mpr hdelta_lt)
    have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
      (f := f) hana hbnd word' hδ (y := x₀) hcenter
    have hjet := hjetId word'
    rw [hjet]
    have hjetbound : ‖complexIndependentJet word' f x₀‖ ≤
        M₁ * Real.exp (cball * s) * ((N + 1) / r) ^ word'.length := by
      calc
        _ ≤ (M₁ * Real.exp (cball * s)) / δ ^ word'.length := hcauchy
        _ = M₁ * Real.exp (cball * s) * ((N + 1) / r) ^ word'.length := by
          dsimp [δ]
          rw [div_eq_mul_inv, ← inv_pow, inv_div]
    let Q : ℝ := (N + 1) / r
    have hQ : 1 ≤ Q := by
      have hpow : 1 ≤ (Cball * W) ^ (m + 1) := by
        apply one_le_pow₀
        have hprod := mul_le_mul hCball hW (by norm_num) (by positivity)
        simpa using hprod
      have hexpNeg : Real.exp (-(cball * s)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg hcball hs)
      have hrle1 : r ≤ 1 := by
        dsimp [r]
        have hnum : ε * Real.exp (-(cball * s)) ≤ 1 := by
          calc
            _ ≤ 1 * 1 := mul_le_mul hεle hexpNeg (Real.exp_nonneg _) (by norm_num)
            _ = 1 := by ring
        exact (div_le_one (by positivity)).2 (by nlinarith)
      dsimp [Q]
      calc
        (1 : ℝ) ≤ N + 1 := by
          have hN : 0 ≤ N := by dsimp [N]; positivity
          linarith
        _ = (N + 1) / 1 := by ring
        _ ≤ (N + 1) / r := div_le_div_of_nonneg_left (by positivity) hr hrle1
    have hprod : 1 ≤ M₁ * Real.exp (cball * s) * Q ^ word'.length := by
      have hpow : 1 ≤ Q ^ word'.length := one_le_pow₀ hQ
      have hexp : 1 ≤ Real.exp (cball * s) := by
        exact Real.one_le_exp_iff.mpr (mul_nonneg hcball hs)
      calc
        (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ M₁ * Real.exp (cball * s) * Q ^ word'.length := by
          gcongr
    have hmax : max 1 ‖complexIndependentJet word' f x₀‖ ≤
        M₁ * Real.exp (cball * s) * Q ^ word'.length := max_le_iff.mpr ⟨hprod, by
          simpa [Q] using hjetbound⟩
    have hlogjet : logPlusNorm (complexIndependentJet word' f x₀) ≤
        Real.log M₁ + (cball * s) + N * Real.log Q := by
      unfold logPlusNorm
      have hlog := Real.log_le_log (by positivity) hmax
      have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
      have hQpow : 0 < Q ^ word'.length := pow_pos hQpos _
      have hfactor : M₁ * Real.exp (cball * s) * Q ^ word'.length =
          M₁ * (Real.exp (cball * s) * Q ^ word'.length) := by ring
      rw [hfactor,
        Real.log_mul hM₁pos.ne' (mul_pos (Real.exp_pos _) hQpow).ne',
        Real.log_mul (Real.exp_pos _).ne' hQpow.ne', Real.log_exp,
        Real.log_pow] at hlog
      simpa [Q, N, add_assoc] using hlog
    have hlogQ : Real.log Q = Real.log (N + 1) - Real.log ε + cball * s +
        ((m : ℝ) + 1) * (Real.log Cball + T'.path.referenceLog j z.re + 1) := by
      dsimp [Q, r, W]
      rw [Real.log_div (by positivity) hr.ne']
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (lt_of_lt_of_le zero_lt_one hCball).ne' (Real.exp_pos _).ne',
        Real.log_mul hε.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
      push_cast
      ring
    have hKterm : 0 ≤ -Real.log ε + ((m : ℝ) + 1) * (Real.log Cball + 1) := by
      have hepslog : Real.log ε ≤ 0 := Real.log_nonpos hε.le hεle
      have hC0log : 0 ≤ Real.log Cball := Real.log_nonneg hCball
      have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
      have hC1 : 0 ≤ Real.log Cball + 1 := by linarith
      have hprod' : 0 ≤ ((m : ℝ) + 1) * (Real.log Cball + 1) := mul_nonneg hm1 hC1
      linarith
    have hNlog : 0 ≤ Real.log ((nmax : ℝ) + 1) := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ (nmax : ℝ) := Nat.cast_nonneg _
      linarith
    have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
    have hNlogsmall : 0 ≤ Real.log (N + 1) := by
      apply Real.log_nonneg
      linarith [hNnonneg]
    have hlogbound : logPlusNorm (complexIndependentJet word' f x₀) ≤
        (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
          (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cball + 1))) +
        (cball + (nmax : ℝ) * cball) * s +
        ((nmax : ℝ) * ((m : ℝ) + 1)) * T'.path.referenceLog j z.re := by
      rw [hlogQ] at hlogjet
      have hterm1 : N * Real.log (N + 1) ≤
          (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
        mul_le_mul hNle (Real.log_le_log (by positivity) (by linarith)) hNlogsmall
          (by positivity)
      have hterm2 : N * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cball + 1)) ≤
          (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cball + 1)) :=
        mul_le_mul hNle le_rfl hKterm (by positivity)
      have hterm3 : N * (((m : ℝ) + 1) * T'.path.referenceLog j z.re) ≤
          (nmax : ℝ) * (((m : ℝ) + 1) * T'.path.referenceLog j z.re) :=
        mul_le_mul_of_nonneg_right hNle (by positivity)
      have hterm4 : (1 + N) * cball * s ≤ (1 + (nmax : ℝ)) * cball * s := by
        have hNplus : 1 + N ≤ 1 + (nmax : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hNplus hcball) hs
      have hsplit :
          Real.log M₁ + cball * s + N *
            (Real.log (N + 1) - Real.log ε + cball * s +
              ((m : ℝ) + 1) * (Real.log Cball + T'.path.referenceLog j z.re + 1)) =
          Real.log M₁ + N * Real.log (N + 1) +
            N * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cball + 1)) +
            (1 + N) * cball * s +
            N * (((m : ℝ) + 1) * T'.path.referenceLog j z.re) := by ring
      rw [hsplit] at hlogjet
      have hcoeff : (1 + N) * cball * s ≤
          (cball + (nmax : ℝ) * cball) * s := by
        calc
          (1 + N) * cball * s ≤ (1 + (nmax : ℝ)) * cball * s := hterm4
          _ = (cball + (nmax : ℝ) * cball) * s := by ring
      linarith [hlogjet, hterm1, hterm2, hterm3, hcoeff]
    have hlogAbs :
        (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
          (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cball + 1))) +
          ((nmax : ℝ) * ((m : ℝ) + 1)) * T'.path.referenceLog j z.re ≤
        Kabs * (Real.exp (T'.path.referenceLog j z.re) /
          (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
            (T'.geometry.sidePower + 1))) := by
      exact habsorb (T'.path.referenceLog j z.re)
        (Real.exp (T'.path.referenceLog j z.re) /
          (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
            (T'.geometry.sidePower + 1))) T'.geometry.sidePower
        hLjready T'.geometry.sidePower_upper le_rfl
    have hfinal : logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
        K₀ * (((T'.geometry.determination sign j).scale j z).re) := by
      rw [hjet]
      calc
        _ ≤ (Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
              (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cball + 1))) +
              (cball + (nmax : ℝ) * cball) * s +
              ((nmax : ℝ) * ((m : ℝ) + 1)) * T'.path.referenceLog j z.re := hlogbound
        _ ≤ Kabs * (Real.exp (T'.path.referenceLog j z.re) /
              (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
                (T'.geometry.sidePower + 1))) + (cball + (nmax : ℝ) * cball) * s := by
              calc
                ((Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
                    (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cball + 1))) +
                    (cball + (nmax : ℝ) * cball) * s) +
                    ((nmax : ℝ) * ((m : ℝ) + 1)) * T'.path.referenceLog j z.re =
                  ((Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
                    (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cball + 1))) +
                    ((nmax : ℝ) * ((m : ℝ) + 1)) * T'.path.referenceLog j z.re) +
                    (cball + (nmax : ℝ) * cball) * s := by ring
                _ ≤ Kabs * (Real.exp (T'.path.referenceLog j z.re) /
                    (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
                      (T'.geometry.sidePower + 1))) +
                    (cball + (nmax : ℝ) * cball) * s := by
                    linarith only [hlogAbs]
                _ = _ := by ring
        _ ≤ Kabs * (((T'.geometry.determination sign j).scale j z).re) +
              (cball + (nmax : ℝ) * cball) * s := by
              have hmul := mul_le_mul_of_nonneg_left hbuffer hKabs
              calc
                Kabs * (Real.exp (T'.path.referenceLog j z.re) /
                    (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
                      (T'.geometry.sidePower + 1))) +
                      (cball + (nmax : ℝ) * cball) * s =
                    (cball + (nmax : ℝ) * cball) * s +
                      Kabs * (Real.exp (T'.path.referenceLog j z.re) /
                        (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
                          (T'.geometry.sidePower + 1))) := by ring
                _ ≤ (cball + (nmax : ℝ) * cball) * s +
                    Kabs * (((T'.geometry.determination sign j).scale j z).re) :=
                  by linarith only [hmul]
                _ = Kabs * (((T'.geometry.determination sign j).scale j z).re) +
                    (cball + (nmax : ℝ) * cball) * s := by ring
        _ = K₀ * (((T'.geometry.determination sign j).scale j z).re) := by
              dsimp [K₀, s]
              ring_nf
    rw [← hjet]
    exact hfinal
  · have hrawZero : ((X.jet array).toCore X.nodes_pos).raw sign ⟨j.castSucc, α⟩ =
        OneRateLayers.zeroLifted (FlagLift F) (n + k) := by
      change mixedRaw X.centralLifted (X.jet array).tree X.prefixRaw sign ⟨j.castSucc, α⟩ = _
      unfold mixedRaw
      rw [if_neg hidx, if_neg hrawabsent, dif_neg hnotterm]
      unfold MixedWeightedChart.prefixRaw
      rw [if_neg hleadval, dif_neg hν]
    let seedZero : LiftedEvaluation (OneRateLayers.zeroLifted (FlagLift F) (n + k))
        ((seed i).domain sign ⟨j.castSucc, α⟩) T'.input :=
      hrawZero ▸ (seed i).raw sign ⟨j.castSucc, α⟩
    have hjetCastZero : seedZero.jet = ((seed i).raw sign ⟨j.castSucc, α⟩).jet :=
      finalRoomGrowth_liftedEvaluationJet_cast hrawZero ((seed i).raw sign ⟨j.castSucc, α⟩)
    obtain ⟨V, rRep, hVopen, hzV, htag, hrep⟩ := seedZero.locally_represented z hzseed
    have hrepAt := hrep z ⟨hzV, hzseed⟩
    have hjetZero : ((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z = 0 := by
      calc
        _ = ((seed i).raw sign ⟨j.castSucc, α⟩).jet word' z :=
          (hE i).raw_jet sign ⟨j.castSucc, α⟩ word' z hzseed
        _ = seedZero.jet word' z := by rw [← hjetCastZero]
        _ = complexIndependentJet word' (fun _ => (0 : ℂ)) x₀ := by
          have h := hrepAt.2 word'
          simpa [OneRateLayers.zeroLifted, ExactZeroCharts.holomorphicLiftedFunction, x₀] using h
        _ = 0 := by
          rw [finalRoomGrowth_complexIndependentJet_const_zero]
    have hfinal : logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
        K₀ * (((T'.geometry.determination sign j).scale j z).re) := by
      rw [hjetZero]
      simp only [logPlusNorm, norm_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1), Real.log_one]
      positivity
    exact hfinal

end Hilbert16.MixedLayers
