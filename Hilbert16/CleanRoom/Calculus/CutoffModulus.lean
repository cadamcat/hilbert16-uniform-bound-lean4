import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DeterminationComparison
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.OneRateLayers.Pending.LeadBandAboveSide
import Hilbert16.OneRateLayers.Pending.LeadBandBelowSide
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Endpoint
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.FarAbsorption
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.GapAbsorption
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Numerics
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.CutoffGtCosines
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.LargeSlopeCosines
import Hilbert16.Separation.OuterPhase
/-! # The modulus of an earlier dependent scale

In one determination of a controlled family the real part of a retained scale dominates those of the later ones, at any
height above the real axis. The modulus of an earlier dependent scale, whose row starts in the retained nodes, dominates the
scale of the band: near the band by the displacement of the row, and far from it by its leading real part.
Source: `02-flags.tex:581–727`; `04-calculus.tex:455–489`; `08-mixed.tex:1185–1214`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PrefixLeadModulus
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

theorem scale_re {P : FreePath F} (D : BandDetermination P) (l : Fin m) (z : ℂ) :
    (D.scale l z).re = Real.exp (D.logarithm l z).re * Real.cos (D.logarithm l z).im := by
  rw [BandDetermination.scale, Complex.exp_re]

theorem cos_pos {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j l : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).domain)
    (hl : j ≤ l) : 0 < Real.cos ((G.determination sign j).logarithm l z).im := by
  have h := scale_re_pos_on_band G hl hz
  rw [scale_re] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

/-- Above the owning node the cosines are at least a multiple of the reciprocal rate. Source: `02-flags.tex:389–404`. -/
theorem exists_cosine_margin (A : ControlledPacketTests F b R ι) :
    ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → 0 ≤ signedHeight sign z → Far (A.test i).path L z.re →
      ∀ l, j < l → 1 / (12 * (A.test i).path.rate l z.re) ≤
        Real.cos (((A.test i).geometry.determination sign j).logarithm l z).im := by
  obtain ⟨L₁, h₁⟩ := exists_error A (ε := 1 / 2) (by norm_num)
  refine ⟨max L₁ (bound A), fun i sign j z hz height far l hl => ?_⟩
  let G := (A.test i).geometry
  let P := (A.test i).path
  have he := h₁ i sign j z hz (far.mono (le_max_left _ _))
  have M1 := one_le_bound A
  have fM := far.mono (le_max_right L₁ (bound A))
  have hat : atHeight sign z.re (signedHeight sign z) ∈ (G.room sign j).domain := by rwa [atHeight_signedHeight]
  have key := cos_later_ge_min_rate_gap G hat le_rfl hl height he
  rw [cos_signedPhase, cos_signedPhase, atHeight_signedHeight] at key
  refine le_trans ?_ key
  have rl : 1 ≤ P.rate l z.re := M1.trans (fM.rate l)
  have rj : 1 ≤ P.rate j z.re := M1.trans (fM.rate j)
  have gap : 1 ≤ P.rate j z.re - P.rate l z.re := by
    have h1 := (div_le_iff₀ G.constant_positive).mp (G.real_gap_bounds sign j j l z.re hz.1 hl).1
    have h2 := fM.gap j l hl
    have h3 : 0 ≤ P.rate j z.re - P.rate l z.re := sub_nonneg.mpr (G.real_rate_order sign j j l z.re hz.1 hl).le
    have h4 := mul_le_mul_of_nonneg_left (constant_le A i) h3
    have h5 : bound A * 1 ≤ bound A * (P.rate j z.re - P.rate l z.re) := by
      rw [mul_one]
      nlinarith
    exact le_of_mul_le_mul_left h5 (bound_pos A)
  have hc := (cos_pos G hz le_rfl).le
  have h6 : 1 / (2 * P.rate l z.re) ≤ min 1 (Real.cos ((G.determination sign j).logarithm j z).im +
      (P.rate j z.re - P.rate l z.re) / P.rate j z.re) := by
    refine le_min ?_ ?_
    · rw [div_le_one (by linarith)]
      linarith
    · refine le_trans ?_ (le_add_of_nonneg_left hc)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  calc 1 / (12 * P.rate l z.re) = 1 / (2 * P.rate l z.re) / 6 := by
        rw [div_div]
        congr 1
        ring
    _ ≤ _ := div_le_div_of_nonneg_right h6 (by norm_num)

/-- A polynomial with logarithmic factors in a gap is absorbed by its exponential. -/
theorem exists_gap_absorption (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) (p : ℕ) :
    ∃ X, 1 ≤ X ∧ ∀ g, X ≤ g → K * (1 + M * (g * (1 + Real.log g) ^ p)) ≤ Real.exp g := by
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (eventually_mul_one_add_pow_le_exp (K * (1 + M)) (p + 1))
  refine ⟨max X 1, le_max_right _ _, fun g hg => ?_⟩
  have g1 : 1 ≤ g := (le_max_right _ _).trans hg
  refine le_trans ?_ (hX g ((le_max_left _ _).trans hg))
  rw [mul_assoc K]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hlog : 1 + Real.log g ≤ 1 + g := by linarith [Real.log_le_self (by linarith : (0 : ℝ) ≤ g)]
  have hlog0 : 0 ≤ 1 + Real.log g := by linarith [Real.log_nonneg g1]
  have h1 : (1 + Real.log g) ^ p ≤ (1 + g) ^ p := pow_le_pow_left₀ hlog0 hlog p
  have h2 : g * (1 + Real.log g) ^ p ≤ (1 + g) ^ (p + 1) := by
    rw [pow_succ']
    exact mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  have h3 : 1 ≤ (1 + g) ^ (p + 1) := one_le_pow₀ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 hM]

/-- In the determination of an earlier band, the real part of a later scale dominates those behind it.
Source: `02-flags.tex:389–404,581–727`. -/
theorem exists_later_ratio (A : ControlledPacketTests F b R ι) (K : ℝ) (hK : 0 ≤ K) :
    ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → 0 ≤ signedHeight sign z → Far (A.test i).path L z.re →
      ∀ x l, j < x → x < l → K * (((A.test i).geometry.determination sign j).scale l z).re ≤
        (((A.test i).geometry.determination sign j).scale x z).re := by
  obtain ⟨L₁, h₁⟩ := exists_error A (ε := 1 / 2) (by norm_num)
  obtain ⟨L₂, h₂⟩ := exists_cosine_margin A
  have M0 := bound_pos A
  obtain ⟨X, X1, hX⟩ := exists_gap_absorption (3 * K) (18 * Real.pi * bound A) (by positivity)
    (by have := Real.pi_pos; positivity) A.polylogBound
  refine ⟨max (max L₁ L₂) X, fun i sign j z hz height far x l jx xl => ?_⟩
  let G := (A.test i).geometry
  let P := (A.test i).path
  let D := G.determination sign j
  have he := h₁ i sign j z hz (far.mono ((le_max_left _ _).trans (le_max_left _ _)))
  have margin := h₂ i sign j z hz height (far.mono ((le_max_right _ _).trans (le_max_left _ _))) x jx
  have fX := far.mono (le_max_right (max L₁ L₂) X)
  have rx := rate_pos hz x
  let g := P.referenceLog x z.re - P.referenceLog l z.re
  have hg : X ≤ g := fX.gap x l xl
  have g1 : 1 ≤ g := X1.trans hg
  have cosine := cos_later_le_cos_earlier_mul G hz jx.le xl height he (c := 1 / 12) (by norm_num) (by
    refine le_trans (le_of_eq ?_) margin
    rw [div_div])
  have rates : P.rate x z.re - P.rate l z.re ≤ bound A * (g * (1 + Real.log g) ^ A.polylogBound) := by
    refine (G.real_gap_bounds sign j x l z.re hz.1 xl).2.trans ?_
    have hb : 1 ≤ 1 + Real.log g := by linarith [Real.log_nonneg g1]
    rw [mul_assoc]
    exact mul_le_mul (constant_le A i) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (A.polylog_bound i)) (by linarith))
      (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) M0.le
  have rx1 := (abs_le.mp (G.angular_real sign j x z jx.le hz)).1
  have rl1 := (abs_le.mp (G.angular_real sign j l z (jx.trans xl).le hz)).2
  have cx := cos_pos G hz jx.le
  have cl := cos_pos G hz (jx.trans xl).le
  have pi0 := Real.pi_pos
  have factor : 1 + 3 * Real.pi / (2 * (1 / 12)) * (P.rate x z.re - P.rate l z.re) ≤
      1 + 18 * Real.pi * bound A * (g * (1 + Real.log g) ^ A.polylogBound) := by
    have : 3 * Real.pi / (2 * (1 / 12)) = 18 * Real.pi := by ring
    rw [this, mul_assoc (18 * Real.pi)]
    linarith [mul_le_mul_of_nonneg_left rates (by positivity : 0 ≤ 18 * Real.pi)]
  have absorbed := hX g hg
  have e1 : Real.exp (1 : ℝ) ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have exps : Real.exp (D.logarithm l z).re ≤ 3 * Real.exp (-g) * Real.exp (D.logarithm x z).re := by
    calc Real.exp (D.logarithm l z).re ≤ Real.exp (1 + -g + (D.logarithm x z).re) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (D.logarithm l z).re - P.referenceLog l z.re ≤ 1 / 2 := rl1.trans he
          have h2 : -(1 / 2) ≤ (D.logarithm x z).re - P.referenceLog x z.re := (neg_le_neg he).trans rx1
          dsimp only [g]
          linarith
      _ = Real.exp 1 * Real.exp (-g) * Real.exp (D.logarithm x z).re := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [scale_re, scale_re]
  let ex := Real.exp (D.logarithm x z).re
  let c := Real.cos (D.logarithm x z).im
  let q := 1 + 18 * Real.pi * bound A * (g * (1 + Real.log g) ^ A.polylogBound)
  have q0 : 0 ≤ q := by
    have hb : 0 ≤ 1 + Real.log g := by linarith [Real.log_nonneg g1]
    dsimp only [q]
    positivity
  calc K * (Real.exp (D.logarithm l z).re * Real.cos (D.logarithm l z).im)
      ≤ K * ((3 * Real.exp (-g) * ex) * (c * q)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul exps (cosine.trans (mul_le_mul_of_nonneg_left factor cx.le)) cl.le ?_) hK
        positivity
    _ = (3 * K * q) * Real.exp (-g) * (ex * c) := by ring
    _ ≤ Real.exp g * Real.exp (-g) * (ex * c) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right absorbed (Real.exp_pos _).le) ?_
        exact mul_nonneg (Real.exp_pos _).le cx.le
    _ = ex * c := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The real part of the scale of a band dominates the later ones on the whole room, also above its side.
Source: `02-flags.tex:581–634`; `03-separation.tex:114–147`. -/
theorem exists_own_ratio (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (K : ℝ) (hK : 0 ≤ K) :
    ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re →
      K ≤ (A.test i).geometry.sideWeight → ∀ l, j < l → K * (((A.test i).geometry.determination sign j).scale l z).re ≤
        (((A.test i).geometry.determination sign j).scale j z).re := by
  obtain ⟨L₁, h₁⟩ := exists_error A (ε := 1 / 10) (by norm_num)
  obtain ⟨p, _, inside⟩ := rooms
  refine ⟨max (max L₁ 0) (8 * (1 + K)), fun i sign j z hz far weight l jl => ?_⟩
  by_cases hs : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re
  · exact leadBand_ratio_belowSide (A.test i).geometry jl hz hs hK weight
  · obtain ⟨hup, hsw⟩ := (inside i).2.2.1 sign j z.re hz.1
    refine leadBand_ratio_aboveSide (A.test i).geometry jl hz (not_le.mp hs) hup hsw (inside i).2.2.2.1 hK weight
      (h₁ i sign j z hz (far.mono ((le_max_left _ _).trans (le_max_left _ _)))) ?_ ((far.mono (le_max_right _ _)).log j)
    linarith [(far.mono ((le_max_right L₁ 0).trans (le_max_left _ _))).gap j l jl]

set_option maxHeartbeats 1600000 in
/-- The modulus of an earlier dependent scale, whose row starts in the retained nodes, dominates every node behind it whose
angle is bounded and whose real part is not displaced. Source: `04-calculus.tex:455–489`. -/
theorem exists_modulus (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) {r s : Fin m}
    (hr : r ∉ Set.range F.freeNode) (ha : 0 < F.coefficient r s) (hzero : ∀ l, l < s → F.coefficient r l = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → 0 ≤ signedHeight sign z → Far (A.test i).path L z.re →
      j ≤ s → ∀ x, r < x → |z.im| * (A.test i).path.rate x z.re ≤ bound A → ∀ value : ℝ,
        value ≤ (A.test i).path.referenceLog x z.re + 1 →
        Real.exp value ≤ δ * Real.exp (((A.test i).geometry.determination sign j).logarithm r z).re := by
  let a := F.coefficient r s
  have ha0 : 0 < a := ha
  let S := ∑ l, |F.coefficient r l|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M := bound A
  have hM1 : 1 ≤ M := one_le_bound A
  have hM : 0 < M := bound_pos A
  let N : ℝ := (R.taylorOrder + 2 : ℝ) * A.commonBound
  have hN : 0 < N := by have := A.commonBound_positive; dsimp only [N]; positivity
  let W := 1 + S / a
  have hW : 0 < W := by dsimp only [W]; positivity
  let κ := a / W
  have hκ : 0 < κ := div_pos ha0 hW
  let D := M + M ^ 3
  have hD : 0 < D := by dsimp only [D]; positivity
  let η := min (1 / 10 : ℝ) (1 / (144 * D))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη10 : η ≤ 1 / 10 := min_le_left _ _
  have hηD : 144 * D * η ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 144 * D)).mp (min_le_right (1 / 10 : ℝ) (1 / (144 * D)))
    change η * (144 * D) ≤ 1 at h
    linarith
  let Anear := 2 * (1 + M) / a
  have hAnear : 0 < Anear := by dsimp only [Anear]; positivity
  obtain ⟨Xgap, _, hXgap⟩ := near_gap_polylog_threshold A.polylogBound
  obtain ⟨L₁, h₁⟩ := exists_error A hη
  obtain ⟨L₂, h₂⟩ := exists_row A hr ha hzero
  obtain ⟨L₃, h₃⟩ := exists_slow_child A Anear hAnear hη
  obtain ⟨L₄, h₄⟩ := exists_displacement A hη
  obtain ⟨L₅, h₅⟩ := exists_later_ratio A W hW.le
  obtain ⟨L₆, h₆⟩ := exists_own_ratio A rooms W hW.le
  let Afar := 2 * a + M
  have hAfar : 0 < Afar := by dsimp only [Afar]; linarith
  let Dfar := Afar + 1
  have hDfar : 0 < Dfar := by dsimp only [Dfar]; linarith
  obtain ⟨Yfar, _, hYfar⟩ := buffered_exp_dominates_sqrt A.bufferBound κ N Dfar (1 - Real.log δ) hκ hDfar.le
  obtain ⟨L, hL1, hlevels⟩ := common_level [Xgap, L₁, L₂, L₃, L₄, L₅, L₆, Yfar, M, 4 * N * M, 2 * (1 - Real.log δ)]
  refine ⟨L, fun i sign j z hz height far hjs x hrx angle value hvalue => ?_⟩
  let P := (A.test i).path
  let G := (A.test i).geometry
  let Det := G.determination sign j
  let X := P.referenceLog x z.re
  let y := P.referenceLog s z.re
  let Rr := P.referenceLog r z.re
  let g := Rr - X
  let v := |z.im|
  have level (q : ℝ) (hq : q ∈ [Xgap, L₁, L₂, L₃, L₄, L₅, L₆, Yfar, M, 4 * N * M, 2 * (1 - Real.log δ)]) : Far P q z.re :=
    far.mono (hlevels q hq)
  have hX1 : 1 ≤ X := hL1.trans (far.log x)
  have hX0 : 0 < X := by linarith
  have hy1 : 1 ≤ y := hL1.trans (far.log s)
  have hg1 : 1 ≤ g := hL1.trans (far.gap r x hrx)
  have hgδ : 2 * (1 - Real.log δ) ≤ g := (level _ (by simp)).gap r x hrx
  have hrate := rate_pos hz
  have hv0 : 0 ≤ v := abs_nonneg _
  have hv1 : v ≤ 1 := abs_im_le_one le_rfl hz (level M (by simp))
  have hNv : N * v ≤ 1 / 4 := by
    have h1 := (mul_le_mul_of_nonneg_left ((level (4 * N * M) (by simp)).rate j) hv0).trans (angle_le hz)
    have h2 : (N * v) * M ≤ (1 / 4 : ℝ) * M := by nlinarith
    exact le_of_mul_le_mul_right h2 hM
  have hvX : v * X ≤ M ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (log_le_rate hz x) hv0
    have h2 := mul_le_mul_of_nonneg_left angle hM.le
    nlinarith
  have herr := h₁ i sign j z hz (level L₁ (by simp))
  obtain ⟨hRlower, hRupper, budget⟩ := h₂ i sign j z hz (level L₂ (by simp))
  change a / 2 * Real.exp y - M ≤ Rr at hRlower
  change Rr ≤ 2 * a * Real.exp y + M at hRupper
  suffices margin : value ≤ (Det.logarithm r z).re + Real.log δ by
    calc Real.exp value ≤ Real.exp ((Det.logarithm r z).re + Real.log δ) := Real.exp_le_exp.mpr margin
      _ = δ * Real.exp (Det.logarithm r z).re := by rw [Real.exp_add, Real.exp_log hδ, mul_comm]
  by_cases hnear : Rr ≤ X ^ 2
  · have hq : (1 + Real.log g) ^ A.polylogBound ≤ X :=
      hXgap X ((level Xgap (by simp)).log x) g hg1 (by dsimp only [g]; linarith)
    have hAexp : Real.exp y ≤ Anear * X ^ 2 := by
      have hx2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
      have hmx := mul_le_mul_of_nonneg_left hx2 hM.le
      dsimp only [Anear]
      rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
      nlinarith
    have slow := h₃ i sign j z hz (level L₃ (by simp)) X s ((level L₃ (by simp)).log x) hvX hAexp
    have gapRate : P.rate r z.re - P.rate x z.re ≤ M * g * (1 + Real.log g) ^ A.polylogBound := by
      refine (G.real_gap_bounds sign j r x z.re hz.1 hrx).2.trans ?_
      have hb : 1 ≤ 1 + Real.log g := by linarith [Real.log_nonneg hg1]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (constant_le A i) (by linarith)) (pow_le_pow_right₀ hb (A.polylog_bound i))
        (pow_nonneg (by linarith) _) (mul_nonneg hM.le (by linarith))
    have harate : v * P.rate r z.re ≤ D * (1 + g) := by
      have h1 := mul_le_mul_of_nonneg_left gapRate hv0
      have h2 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ v * M * g)
      have h3 := mul_le_mul_of_nonneg_left hvX (by positivity : 0 ≤ M * g)
      have h4 : v * P.rate x z.re ≤ M := angle
      dsimp only [D]
      nlinarith [mul_nonneg hM.le (by linarith : 0 ≤ g), pow_pos hM 3]
    have half := half_gap_loss hg1 hD hη.le hη10 hηD hη.le le_rfl (mul_nonneg hv0 (hrate r).le) harate
      (mul_nonneg hv0 (hrate s).le) slow hNv
    have loss := row_displacement hr hjs hzero hz hv1 herr
      (fun l hsl => h₄ i sign j z hz height (level L₄ (by simp)) l (hjs.trans hsl)) budget
    have loss' : |(Det.logarithm r z).re - Rr| ≤ g / 2 := by
      refine loss.trans (le_trans (le_of_eq ?_) half)
      dsimp only [N, v, P]
      ring
    have lower := (abs_le.mp loss').1
    dsimp only [g] at lower hgδ ⊢
    change value ≤ X + 1 at hvalue
    linarith
  · have hxSquare : X ^ 2 ≤ Afar * Real.exp y := by
      have hexy : 1 ≤ Real.exp y := Real.one_le_exp (by linarith)
      have hMexp := mul_le_mul_of_nonneg_left hexy hM.le
      dsimp only [Afar]
      nlinarith
    have hDsq : Afar ≤ Dfar ^ 2 := by dsimp only [Dfar]; nlinarith [sq_nonneg Afar]
    have heqExp : Real.exp y = Real.exp (y / 2) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hxSquare' : X ^ 2 ≤ (Dfar * Real.exp (y / 2)) ^ 2 := by
      calc X ^ 2 ≤ Afar * Real.exp y := hxSquare
        _ ≤ Dfar ^ 2 * Real.exp y := mul_le_mul_of_nonneg_right hDsq (Real.exp_pos _).le
        _ = _ := by rw [mul_pow, ← heqExp]
    have hxRoot : X ≤ Dfar * Real.exp (y / 2) := (sq_le_sq₀ hX0.le (by positivity)).mp hxSquare'
    have weight : W ≤ G.sideWeight := by
      have h := G.dependency_dominance r s ha hzero
      dsimp only [W, S, a]
      linarith
    let Z : Fin m → ℂ := fun l => Det.scale l z
    have hpos : ∀ l, s ≤ l → 0 ≤ (Z l).re := fun l hsl => (scale_re_pos_on_band G (hjs.trans hsl) hz).le
    have hrat : ∀ l, s < l → W * (Z l).re ≤ (Z s).re := by
      intro l hsl
      rcases eq_or_lt_of_le hjs with rfl | h
      · exact h₆ i sign j z hz (level L₆ (by simp)) weight l hsl
      · exact h₅ i sign j z hz height (level L₅ (by simp)) s l h hsl
    have hrow := row_lower_of_ratio (F.coefficient r) s ha hzero Z hpos hrat
    have hbgLower : -N ≤ (Det.background z r).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (controlled_background_norm_le A (r := r) hz hv1))).1
    have hlogLower : κ * (Z s).re - N ≤ (Det.logarithm r z).re := by
      rw [Det.dependency_identity z (G.domain_inside sign j hz) r hr, Complex.add_re]
      dsimp only [κ, W, S, a, Z, BandDetermination.scale] at hrow ⊢
      linarith
    have hpow : (1 + y) ^ G.bufferPower ≤ (1 + y) ^ A.bufferBound := pow_le_pow_right₀ (by linarith) (A.buffer_bound i)
    have hbuffer : Real.exp y / (1 + y) ^ A.bufferBound ≤ (Z s).re := by
      calc Real.exp y / (1 + y) ^ A.bufferBound ≤ Real.exp y / (1 + y) ^ G.bufferPower :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow
        _ ≤ (Z s).re := G.retained_buffer sign j s z hjs hz
    have hlogLower' : κ * Real.exp y / (1 + y) ^ A.bufferBound - N ≤ (Det.logarithm r z).re := by
      have h := mul_le_mul_of_nonneg_left hbuffer hκ.le
      rw [← mul_div_assoc] at h
      exact (sub_le_sub_right h N).trans hlogLower
    have hfar := hYfar y ((level Yfar (by simp)).log s)
    change value ≤ X + 1 at hvalue
    linarith

#print axioms exists_later_ratio
#print axioms exists_modulus

end Hilbert16.CleanRoom.ScaleLoss
