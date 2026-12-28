import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DefinableReducedWritings
import Hilbert16.Preparation.DistinctCenterRecenterCovers
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.TerminalModels.AnnulusZoneRootPkg
import Hilbert16.TerminalModels.BoxDataChoice
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.LaterFrameRootAssembly
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.Pending.DefinableChoiceLast
import Hilbert16.TerminalModels.Pending.HolomorphicLipschitz
import Hilbert16.TerminalModels.RootChartCover
/-! # Prepared simple-root boxes from small values and slopes

Let a piece carry pure-time profiles and a bounded analytic factor with room
around a center, and suppose that at every realized point the factor is small,
has state slope at least `1/4`, and its state lies in a fixed narrow window.
Then the realized states lie on monotone intervals ending at nearby real
zeros, which come from holomorphic root charts of uniform radii; the zero in a
fixed interval around the window is the root, and at zero profile it is
chosen definably. This is a prepared simple-root box at tolerance one.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The factor arguments `(o(p), Y, w)`. -/
def seedArgs {n r : ℕ} (o : Space a → Space n) (p : Space a) (Y : Space r) (w : ℝ) :
    Space (n + r + 1) :=
  Fin.append (Fin.append (o p) Y) (fun _ : Fin 1 => w)

/-- Real zeros at zero profile in a state interval, with arguments in a ball. -/
def seedZeroSet {n r : ℕ} (E : BoundedAnalyticField (n + r + 1)) (C : ComplexSpace (n + r + 1))
    (R : ℝ) (o : Space a → Space n) (lo hi : ℝ) : Set (Space (a + 1)) :=
  {y | lo ≤ y (Fin.last a) ∧ y (Fin.last a) ≤ hi ∧
    complexify (seedArgs o (Fin.init y) (0 : Space r) (y (Fin.last a))) ∈ ball C R ∧
    E.realValue (seedArgs o (Fin.init y) (0 : Space r) (y (Fin.last a))) = 0}

theorem seedZeroSet_definable {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (C : ComplexSpace (n + r + 1)) {R : ℝ} (hR : 0 < R) (hroom : ball C (2 * R) ⊆ E.domain)
    {o : Space a → Space n} (ho : ∀ k, GloballySubanalyticOn univ (fun p => o p k))
    (lo hi : ℝ) : GloballySubanalytic (seedZeroSet E C R o lo hi) := by
  have hU := globallySubanalytic_univ (a + 1)
  let args : Space (a + 1) → Space (n + r + 1) := fun y =>
    seedArgs o (Fin.init y) (0 : Space r) (y (Fin.last a))
  have hargs (i : Fin (n + r + 1)) : GloballySubanalyticOn univ (fun y => args y i) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa only [args, seedArgs, Fin.append_left] using
          GloballySubanalyticOn.comp_init hU (ho i)
      · simpa only [args, seedArgs, Fin.append_left, Fin.append_right, Pi.zero_apply] using
          GloballySubanalyticOn.const hU (0 : ℝ)
    · simpa only [args, seedArgs, Fin.append_right] using
        GloballySubanalyticOn.coordinate hU (Fin.last a)
  let B1 : Set (Space (a + 1)) := {y | y ∈ univ ∧ dist (fun i => (args y i : ℂ)) C < R}
  have hB1 : GloballySubanalytic B1 := globallySubanalytic_complex_ball hU (fun i y => args y i)
    hargs C hR
  have hB1U : B1 ⊆ univ := fun _ _ => mem_univ _
  have hg : GloballySubanalyticOn B1 (fun y => E.realValue (args y)) :=
    (realValue_definable_on_ball E C hR hroom).comp hB1 args
      (fun i => Hilbert16.ScalarSubdivision.globallySubanalyticOn_mono (hargs i) hB1 hB1U)
      (fun y hy => hy.2)
  have hlast : GloballySubanalyticOn B1 (fun y => y (Fin.last a)) :=
    GloballySubanalyticOn.coordinate hB1 _
  have h1 := hg.eq_const 0
  have h2 := GloballySubanalyticOn.le_locus hB1 (GloballySubanalyticOn.const hB1 lo) hlast
  have h3 := GloballySubanalyticOn.le_locus hB1 hlast (GloballySubanalyticOn.const hB1 hi)
  convert (h2.inter h3).inter h1 using 1
  ext y
  simp only [seedZeroSet, B1, args, mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, mem_ball]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h3, h1⟩, h3, h2⟩, h3, h4⟩
  · rintro ⟨⟨⟨h3, h1⟩, -, h2⟩, -, h4⟩
    exact ⟨h1, h2, h3, h4⟩

theorem norm_complexify_append_sub {n r : ℕ} (u : Space n) (Y Y' : Space r) :
    ‖complexify (Fin.append u Y') - complexify (Fin.append u Y)‖ ≤ ‖Y' - Y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [complexify, Fin.append_left]
  · simp only [complexify, Pi.sub_apply, Fin.append_right]
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact norm_le_pi_norm (Y' - Y) j

theorem complexify_seedArgs {n r : ℕ} (o : Space a → Space n) (p : Space a) (Y : Space r)
    (w : ℝ) : complexify (seedArgs o p Y w) =
      jointArgs (complexify (Fin.append (o p) Y)) (w : ℂ) :=
  complexify_jointArgs _ _

/-- A slice of the real value through a point whose arguments lie in the
domain has its complex derivative's norm as real slope. -/
theorem seed_slope_eq {m : ℕ} (E : BoundedAnalyticField (m + 1)) (g : Space m) {w ρ : ℝ}
    (hρ : 0 < ρ) (hdom : ∀ t : ℝ, |t - w| < ρ → jointArgs (complexify g) (t : ℂ) ∈ E.domain) :
    |deriv (fun t : ℝ => E.realValue (Fin.append g (fun _ : Fin 1 => t))) w| =
      ‖deriv (fun z => E.value (jointArgs (complexify g) z)) (w : ℂ)‖ := by
  have hw : jointArgs (complexify g) (w : ℂ) ∈ E.domain := hdom w (by simpa using hρ)
  have hφ : DifferentiableAt ℂ (fun z => E.value (jointArgs (complexify g) z)) (w : ℂ) :=
    ((E.analytic _ hw).comp ((jointArgs_analytic (complexify g, (w : ℂ))).comp
      (analyticAt_const.prod analyticAt_id))).differentiableAt
  rw [slice_eq_re]
  refine abs_real_deriv_eq_norm_deriv_local hρ hφ fun t ht => ?_
  have h : complexify (Fin.append g (fun _ : Fin 1 => t)) ∈ E.domain →
      (E.value (complexify (Fin.append g (fun _ : Fin 1 => t)))).im = 0 :=
    E.real_values (Fin.append g (fun _ : Fin 1 => t))
  rw [complexify_jointArgs] at h
  exact h (hdom t ht)

/-- Prepared simple-root boxes from small values, slopes and narrow state
windows. The window width and the smallness depend only on the bound of the
factor and its room. Source: 09-subdivision.tex:365–401. -/
theorem exists_seed_root_box (profiles : ScalarProfiles a) {n : ℕ}
    (E : BoundedAnalyticField (n + profiles.count + 1)) {ρb : ℝ} (hρb : 0 < ρb) :
    ∃ w₀ s₀ : ℝ, 0 < w₀ ∧ 0 < s₀ ∧
      ∀ (W : ScalarIdentityPiece A), W.HasLiteralChartAtlas →
        ∀ (C : ComplexSpace (n + profiles.count + 1)),
        ball C (16 * ρb) ⊆ E.domain → ∀ (vb : ℝ) (o : Space a → Space n)
        (amp : Space a → ℝ) (lam : ℚ),
        (∀ j, profiles.statePower j = 0) →
        (∀ k, GloballySubanalyticOn univ (fun p => o p k)) →
        (∀ j, GloballySubanalyticOn univ (fun p => profiles.coefficient j p)) →
        (∀ x ∈ W.region,
          0 < amp (fun i => x (Fin.castAdd 2 i)) ∧
          complexify (seedArgs o (fun i => x (Fin.castAdd 2 i))
            (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1)
            (W.coordinate x).2) ∈ ball C ρb ∧
          |(W.coordinate x).2 - vb| < w₀ ∧
          ‖profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1‖ < w₀ ∧
          |E.realValue (seedArgs o (fun i => x (Fin.castAdd 2 i))
            (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1)
            (W.coordinate x).2)| ≤ s₀ ∧
          1 / 4 ≤ |deriv (fun w => E.realValue (seedArgs o (fun i => x (Fin.castAdd 2 i))
            (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1) w))
            (W.coordinate x).2| ∧
          W.scalar (fun i => x (Fin.castAdd 2 i)) (W.coordinate x) =
            amp (fun i => x (Fin.castAdd 2 i)) * Real.rpow (W.coordinate x).1 (lam : ℝ) *
              E.realValue (seedArgs o (fun i => x (Fin.castAdd 2 i))
                (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1)
                (W.coordinate x).2)) →
        Nonempty (PreparedRootBox W 1) := by
  classical
  obtain ⟨δ₁, δ₂, s₀p, hδ₁, hδ₂, hs₀p, hδ₁ρ, hδ₂ρ, hpkg⟩ := box_root_package E hρb
  set w₀ := min (min (δ₁ / 64) (δ₂ / 16)) (1 / 2) with hw₀def
  set s₀ := min (min s₀p (δ₂ / 128)) (1 / 16) with hs₀def
  have hw₀ : 0 < w₀ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hs₀ : 0 < s₀ := lt_min (lt_min hs₀p (by positivity)) (by norm_num)
  have hw₀1 : w₀ ≤ δ₁ / 64 := (min_le_left _ _).trans (min_le_left _ _)
  have hw₀2 : w₀ ≤ δ₂ / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hw₀3 : w₀ ≤ 1 / 2 := min_le_right _ _
  have hs₀1 : s₀ ≤ s₀p := (min_le_left _ _).trans (min_le_left _ _)
  have hs₀2 : s₀ ≤ δ₂ / 128 := (min_le_left _ _).trans (min_le_right _ _)
  have hs₀3 : s₀ ≤ 1 / 16 := min_le_right _ _
  refine ⟨w₀, s₀, hw₀, hs₀, ?_⟩
  intro W hatlas C hroom vb o amp lam hpt ho hcoef hx
  set lo := vb - δ₂ / 2 with hlo
  set hi := vb + δ₂ / 2 with hhi
  have h8 : ball C (2 * (8 * ρb)) ⊆ E.domain := by
    rw [show 2 * (8 * ρb) = 16 * ρb by ring]; exact hroom
  obtain ⟨t₀, ht₀def, ht₀⟩ := exists_definable_choice_last
    (seedZeroSet_definable E C (by positivity : (0 : ℝ) < 8 * ρb) h8 ho lo hi)
  let root : Space a → Space profiles.count → ℝ := fun p Y =>
    if Y = 0 then t₀ p else
      if h : ∃ w, lo ≤ w ∧ w ≤ hi ∧ E.realValue (seedArgs o p Y w) = 0 then h.choose else 0
  -- the analysis at one realized point
  have key : ∀ x ∈ W.region,
      root (fun i => x (Fin.castAdd 2 i))
          (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1) =
        root (fun i => x (Fin.castAdd 2 i))
          (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1) ∧
      |(W.coordinate x).2 - root (fun i => x (Fin.castAdd 2 i))
          (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1)| < 1 ∧
      (∀ Y : Space profiles.count, ‖Y - profiles.value (fun i => x (Fin.castAdd 2 i))
          (W.coordinate x).1 1‖ < δ₁ / 32 →
        E.realValue (seedArgs o (fun i => x (Fin.castAdd 2 i)) Y
          (root (fun i => x (Fin.castAdd 2 i)) Y)) = 0 ∧
        1 / 16 ≤ |deriv (fun w => E.realValue (seedArgs o (fun i => x (Fin.castAdd 2 i)) Y w))
          (root (fun i => x (Fin.castAdd 2 i)) Y)|) ∧
      (∀ w ∈ uIcc (root (fun i => x (Fin.castAdd 2 i))
          (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1))
          (W.coordinate x).2,
        complexify (seedArgs o (fun i => x (Fin.castAdd 2 i))
          (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1) w) ∈
            ball C (8 * ρb) ∧
        1 / 32 ≤ |deriv (fun w => E.realValue (seedArgs o (fun i => x (Fin.castAdd 2 i))
          (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1) w)) w|) := by
    intro x hxW
    set p : Space a := fun i => x (Fin.castAdd 2 i)
    set z := (W.coordinate x).2
    set X := profiles.value p (W.coordinate x).1 1
    obtain ⟨-, hball, hzvb, hXs, hval, hder, -⟩ := hx x hxW
    set g : Space (n + profiles.count) := Fin.append (o p) X
    have hvb : jointArgs (complexify g) (z : ℂ) ∈ ball C ρb := by
      rw [← complexify_seedArgs]; exact hball
    obtain ⟨z₀, hz₀, Rc, hRcan, hRc, hRc0, hseg⟩ := hpkg C hroom g z hvb hder (hval.trans hs₀1)
    have hz₀z : |z₀ - z| ≤ δ₂ / 16 := by
      have : 8 * |E.realValue (Fin.append g (fun _ : Fin 1 => z))| ≤ 8 * s₀ := by
        have := hval; unfold seedArgs at this; linarith
      linarith
    have hz₀1 : |z₀ - z| ≤ 1 / 2 := by
      have : 8 * |E.realValue (Fin.append g (fun _ : Fin 1 => z))| ≤ 8 * s₀ := by
        have := hval; unfold seedArgs at this; linarith
      linarith
    -- profiles near the realized one
    have hnear : ∀ Y : Space profiles.count, ‖Y - X‖ < δ₁ / 32 →
        complexify (Fin.append (o p) Y) ∈ ball (complexify g) δ₁ ∧
        ‖Rc (complexify (Fin.append (o p) Y)) - z₀‖ ≤ δ₂ / 8 := by
      intro Y hY
      have hd : ‖complexify (Fin.append (o p) Y) - complexify g‖ ≤ ‖Y - X‖ :=
        norm_complexify_append_sub (o p) X Y
      refine ⟨by rw [mem_ball, dist_eq_norm]; linarith, ?_⟩
      have hL := norm_sub_le_of_bounded_holomorphic (F := fun β => Rc β - (z₀ : ℂ))
        (q := complexify g) (r := δ₁) (B := δ₂) hδ₁
        ((hRcan.differentiableOn).sub_const _)
        (fun u hu => le_of_lt (by have := (hRc u hu).1; rwa [mem_ball, dist_eq_norm] at this))
        (u := complexify g) (mem_ball_self (by positivity))
        (v := complexify (Fin.append (o p) Y)) (by linarith)
      simp only [hRc0, sub_self, sub_zero] at hL
      calc ‖Rc (complexify (Fin.append (o p) Y)) - z₀‖ ≤
            4 * δ₂ / δ₁ * ‖complexify (Fin.append (o p) Y) - complexify g‖ := hL
        _ ≤ 4 * δ₂ / δ₁ * (δ₁ / 32) := by
            gcongr; linarith
        _ = δ₂ / 8 := by field_simp; ring
    -- the zero of a nearby profile in the window
    have hzero : ∀ Y : Space profiles.count, ‖Y - X‖ < δ₁ / 32 →
        root p Y = (Rc (complexify (Fin.append (o p) Y))).re ∧
        E.realValue (seedArgs o p Y (root p Y)) = 0 ∧
        1 / 16 ≤ |deriv (fun w => E.realValue (seedArgs o p Y w)) (root p Y)| := by
      intro Y hY
      obtain ⟨hβ, hlip⟩ := hnear Y hY
      set β := complexify (Fin.append (o p) Y)
      obtain ⟨hRb, hRz, hRd, hRu, hRm, hRre⟩ := hRc β hβ
      have him : (Rc β).im = 0 := hRre _ rfl
      set w' := (Rc β).re
      have hw' : (w' : ℂ) = Rc β := Complex.ext (by simp [w']) (by simp [him])
      have hw'z₀ : |w' - z₀| ≤ δ₂ / 8 := by
        have : ‖((w' - z₀ : ℝ) : ℂ)‖ ≤ δ₂ / 8 := by push_cast; rw [hw']; exact hlip
        rwa [Complex.norm_real, Real.norm_eq_abs] at this
      have hw'I : lo ≤ w' ∧ w' ≤ hi := by
        have h1 := abs_le.mp hw'z₀; have h2 := abs_le.mp hz₀z
        have h3 := abs_lt.mp hzvb
        constructor <;> linarith
      have hw'val : E.realValue (seedArgs o p Y w') = 0 := by
        have : E.realValue (seedArgs o p Y w') = (E.value (jointArgs β (w' : ℂ))).re := by
          show (E.value (complexify (seedArgs o p Y w'))).re = _
          rw [complexify_seedArgs]
        rw [this, hw', hRz]; rfl
      -- uniqueness in the window
      have huniq : ∀ w, lo ≤ w → w ≤ hi → E.realValue (seedArgs o p Y w) = 0 → w = w' := by
        intro w hlo hhi hw0
        have hwz : |w - z| < 2 * ρb := by
          have h3 := abs_lt.mp hzvb
          rw [abs_lt]; constructor <;> linarith
        have hdom : jointArgs β (w : ℂ) ∈ E.domain := by
          apply hroom
          have hβ' : β ∈ ball (complexify g) (2 * ρb) :=
            ball_subset_ball (by linarith) hβ
          have hz' : (w : ℂ) ∈ ball (z : ℂ) (2 * ρb) := by
            rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs]; exact hwz
          exact ball_subset_ball (by linarith) (jointArgs_mem_ball hvb (by positivity) hβ' hz')
        have hv0 : E.value (jointArgs β (w : ℂ)) = 0 := by
          have hre : (E.value (jointArgs β (w : ℂ))).re = 0 := by
            have : E.realValue (seedArgs o p Y w) = (E.value (jointArgs β (w : ℂ))).re := by
              show (E.value (complexify (seedArgs o p Y w))).re = _
              rw [complexify_seedArgs]
            rw [← this]; exact hw0
          have hreal : (E.value (jointArgs β (w : ℂ))).im = 0 := by
            have h : complexify (seedArgs o p Y w) ∈ E.domain →
                (E.value (complexify (seedArgs o p Y w))).im = 0 := E.real_values _
            rw [complexify_seedArgs] at h
            exact h hdom
          exact Complex.ext hre hreal
        have hwb : (w : ℂ) ∈ ball (z₀ : ℂ) δ₂ := by
          rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have h1 := abs_le.mp hz₀z; have h3 := abs_lt.mp hzvb
          rw [abs_lt]; constructor <;> linarith
        have := hRu (w : ℂ) hwb hv0
        rw [← hw'] at this
        exact_mod_cast this
      have hroot : root p Y = w' := by
        by_cases hY0 : Y = 0
        · have hmem : (Fin.snoc p w' : Space (a + 1)) ∈ seedZeroSet E C (8 * ρb) o lo hi := by
            subst hY0
            refine ⟨by simpa using hw'I.1, by simpa using hw'I.2, ?_, by simpa using hw'val⟩
            simp only [Fin.init_snoc, Fin.snoc_last]
            rw [complexify_seedArgs, hw']
            exact ball_subset_ball (by linarith) hRm
          have ht := ht₀ p w' hmem
          simp only [seedZeroSet, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] at ht
          have hr0 : root p Y = t₀ p := by simp [root, hY0]
          rw [hr0]
          subst hY0
          exact huniq _ ht.1 ht.2.1 ht.2.2.2
        · have hex : ∃ w, lo ≤ w ∧ w ≤ hi ∧ E.realValue (seedArgs o p Y w) = 0 :=
            ⟨w', hw'I.1, hw'I.2, hw'val⟩
          have hr0 : root p Y = hex.choose := by simp [root, hY0, hex]
          rw [hr0]
          obtain ⟨h1, h2, h3⟩ := hex.choose_spec
          exact huniq _ h1 h2 h3
      refine ⟨hroot, hroot ▸ hw'val, ?_⟩
      rw [hroot]
      have hslope := seed_slope_eq E (Fin.append (o p) Y) (w := w') (ρ := ρb) hρb (fun t ht => by
        apply hroom
        have hm : jointArgs β (w' : ℂ) ∈ ball C (6 * ρb) := by rw [hw']; exact hRm
        have ht' : (t : ℂ) ∈ ball (w' : ℂ) ρb := by
          rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs]; exact ht
        exact ball_subset_ball (by linarith) (jointArgs_mem_ball hm hρb (mem_ball_self hρb) ht'))
      have hfun : (fun w => E.realValue (seedArgs o p Y w)) =
          (fun t : ℝ => E.realValue (Fin.append (Fin.append (o p) Y) (fun _ : Fin 1 => t))) := rfl
      rw [hfun, hslope, hw']
      linarith
    have hXX : root p X = z₀ := by
      have h := (hzero X (by simp; positivity)).1
      rw [h]
      change (Rc (complexify g)).re = z₀
      rw [hRc0]; simp
    refine ⟨rfl, ?_, fun Y hY => (hzero Y hY).2, fun w hw => ?_⟩
    · rw [hXX, abs_sub_comm]; linarith
    · rw [hXX] at hw
      have hwz : |w - z₀| ≤ |z - z₀| := abs_sub_left_of_mem_uIcc hw
      obtain ⟨h1, h2⟩ := hseg w hwz
      refine ⟨by rw [complexify_seedArgs]; exact h1, h2⟩
  -- the box
  let factor : ScalarFactor a profiles.count :=
    { ordinaryCount := n
      ordinary := o
      center := C
      radius := 8 * ρb
      radius_positive := by positivity
      field := E
      larger_room := h8 }
  have hfv : ∀ p Y w, factor.value p Y w = E.realValue (seedArgs o p Y w) := fun _ _ _ => rfl
  have hfa : ∀ p Y w, factor.arguments p Y w = seedArgs o p Y w := fun _ _ _ => rfl
  have hXsmall : ∀ x ∈ W.region,
      ‖profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1‖ < δ₁ / 64 :=
    fun x hxW => lt_of_lt_of_le (hx x hxW).2.2.2.1 hw₀1
  have hbounds : ∀ x ∈ W.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := profiles.value p (W.coordinate x).1 1
      factor.value p X (root p X) = 0 ∧
        1 / 16 ≤ |deriv (factor.value p X) (root p X)| ∧
        |(W.coordinate x).2 - root p X| < 1 ∧
        factor.value p 0 (root p 0) = 0 ∧
        1 / 16 ≤ |deriv (factor.value p 0) (root p 0)| := by
    intro x hxW
    obtain ⟨-, hlt, hY, -⟩ := key x hxW
    have h0 : ‖(0 : Space profiles.count) - profiles.value (fun i => x (Fin.castAdd 2 i))
        (W.coordinate x).1 1‖ < δ₁ / 32 := by
      rw [zero_sub, norm_neg]; have := hXsmall x hxW; linarith
    have hX : ‖profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1 -
        profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1‖ < δ₁ / 32 := by
      simp; positivity
    exact ⟨(hY _ hX).1, (hY _ hX).2, hlt, (hY _ h0).1, (hY _ h0).2⟩
  let box : TerminalBoxForm W 1 :=
    { profiles := profiles
      pure_time := hpt
      factor := factor
      amplitude := amp
      amplitude_positive := fun x hxW => (hx x hxW).1
      clockPower := lam
      profile_small := fun x hxW j => by
        have h := (hx x hxW).2.2.2.1
        have h2 := norm_le_pi_norm
          (profiles.value (fun i => x (Fin.castAdd 2 i)) (W.coordinate x).1 1) j
        rw [Real.norm_eq_abs] at h2
        linarith
      room := fun x hxW => by
        rw [hfa]; exact ball_subset_ball (by linarith) (hx x hxW).2.1
      identity := fun x hxW => (hx x hxW).2.2.2.2.2.2
      alternative := Or.inr ⟨root, 1 / 16, by norm_num, hbounds, δ₁ / 32, by positivity,
        fun x hxW Y hY => (key x hxW).2.2.1 Y hY⟩ }
  exact ⟨{
    box := box
    atlas := hatlas
    root := root
    margin := 1 / 16
    margin_positive := by norm_num
    bounds := hbounds
    profileRoom := ⟨δ₁ / 32, by positivity, fun x hxW Y hY => (key x hxW).2.2.1 Y hY⟩
    stateRoom := fun x hxW w hw => by
      obtain ⟨h1, h2⟩ := (key x hxW).2.2.2 w hw
      exact ⟨by rw [hfa]; exact h1, by norm_num; exact h2⟩
    ordinary_definable := ho
    coefficient_definable := hcoef
    zeroRoot_definable := by
      have : (fun p => root p 0) = t₀ := by funext p; simp [root]
      rw [this]; exact ht₀def }⟩

#print axioms exists_seed_root_box

end Hilbert16.TerminalModels
