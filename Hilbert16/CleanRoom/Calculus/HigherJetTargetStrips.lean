import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.HigherJetCorrection
import Hilbert16.CleanRoom.Calculus.JetTargetStrips
import Hilbert16.CleanRoom.Calculus.TargetStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Strip tests through targets with a prescribed vertical jet of any order

A strip test through a complex target follows, along the vertical line through the target, the Taylor polynomial of
its real reference. Vertical derivatives up to an order `K` which are close to those of the Taylor polynomial are
reached by adding the higher jet correction at the height of the target. It keeps the target, the low real jets and
the slowness of the tests, and moves the values by little.
Source: `04-calculus.tex:46–57,695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology ContDiff

variable {r : ℕ}

/-- The power of the height lost by a higher jet correction. -/
def higherPower (keep K : ℕ) : ℕ := (keep + K + 3) * (K + 1)

/-- The Taylor order of the real jets used for a vertical jet of order `K`. -/
def higherOrder (keep K : ℕ) : ℕ := higherPower keep K + K

/-- The higher jet corrections of a family at the heights of its points, with prescribed vertical jets which are of
high order in the height. Source: `04-calculus.tex:729–786`. -/
def higherCorrections {κ : Type} (L K : ℕ) (point : κ → ℂ) (δ : κ → Fin r → ℕ → ℂ) (G : ℝ) (G0 : 0 ≤ G)
    (nonreal : ∀ a, (point a).im ≠ 0) (low : ∀ a, |(point a).im| ≤ 1)
    (small : ∀ a j k, k ≤ K → ‖δ a j k‖ ≤ G * |(point a).im| ^ (higherPower L K + 1)) : StripCorrections r κ where
  value a z j := higherCorrection L K (point a).re (point a).im (higherCoeff L K (point a).re (point a).im (δ a j)) z
  entire a j := differentiable_higherCorrection _ _ _ _ _
  real a z j := higherCorrection_star _ _ _ _ _ z
  centre a := (point a).re
  size a := higherConstant L K * G * |(point a).im|
  size_nonneg a := by
    have := higherConstant_nonneg L K
    positivity
  bound := higherConstant L K * G
  size_le a := by
    have := low a
    have : 0 ≤ higherConstant L K * G := mul_nonneg (higherConstant_nonneg L K) G0
    nlinarith
  decay a j z hz := by
    set v := (point a).im
    have v0 : 0 < |v| := abs_pos.mpr (nonreal a)
    have v1 : |v| ≤ 1 := low a
    have D0 : 0 ≤ G * |v| ^ (higherPower L K + 1) := by positivity
    have h := norm_higherCorrection_coeff_le L K (point a).re v0 v1 (δ a j) D0 (fun k hk => small a j k hk) hz
    have ratio : G * |v| ^ (higherPower L K + 1) / |v| ^ ((L + K + 3) * (K + 1)) = G * |v| := by
      unfold higherPower
      rw [pow_succ]
      field_simp
    rw [ratio] at h
    refine h.trans (le_of_eq ?_)
    ring

/-- Strip tests through targets whose vertical derivatives up to the order `K` are prescribed, close to those of the
Taylor polynomial of the real jets. The real jets up to `keep + 1` are those given. The targets are those over
the real points of one sixth of a given ball inside the room. With heights and jets at most one modulus at all points,
the strips are slow after every start. Source: `04-calculus.tex:46–57,660–664,695–786`. -/
theorem exists_higherJetTargetStrips_ball (c : Space r) {near : Set (ComplexSpace r)} {R : ℝ} (R0 : 0 < R)
    (fit : ball (Blueprint.complexify c) R ⊆ near) :
    ∃ box : Set (ComplexSpace r), IsCompact box ∧ box ⊆ near ∧
      ∀ (keep K : ℕ) (M E : ℝ), 0 < M → 0 ≤ E → ∃ back least : ℝ, 0 < back ∧ 0 < least ∧
        ∀ (κ : Type) (point : κ → ℂ) (v : κ → ℕ → Space r) (target : κ → ComplexSpace r)
          (d : κ → ℕ → ComplexSpace r),
          (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) → (∀ a, Blueprint.complexify (v a 0) ∈ ball (Blueprint.complexify c) (R / 2 / 3)) →
          (∀ a e, 0 < e → e ≤ higherOrder keep K + 2 → ‖v a e‖ ≤ M) →
          (∀ a, ‖target a - (fun j => ∑ l ∈ Finset.range (higherOrder keep K + 2 + 1),
            (Complex.I * ((point a).im : ℂ)) ^ l / (l.factorial : ℂ) * (v a l j : ℂ))‖ ≤
              E * |(point a).im| ^ (higherOrder keep K + 3)) →
          (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d a k j - realJet k (jetLine (higherOrder keep K) (v a) j) (point a).im‖ ≤
            E * |(point a).im| ^ (higherPower keep K + 1)) →
          ∃ O : StripTests r c κ,
            (∀ a, MapsTo (O.value a) (interpolationStrip O.width) box) ∧
            (∀ a, point a ∈ interpolationStrip O.width ∧ O.value a (point a) = target a) ∧
            (∀ a e, e ≤ keep + 1 → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re = (v a e j : ℂ)) ∧
            (∀ a k, 0 < k → k ≤ K → ∀ j,
              realJet k (fun w : ℝ => O.value a (((point a).re : ℂ) + Complex.I * w) j) (point a).im = d a k j) ∧
            (∀ a, O.start a = (point a).re - back) ∧
            (∀ centre : κ → ℝ, (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - centre a| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ higherOrder keep K + 2 → ‖v a e‖ ≤ modulus.value (point a).re) →
              O.SlowAbout centre O.start) ∧
            ((∃ modulus : VanishingModulus, ∀ a, |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ higherOrder keep K + 2 → ‖v a e‖ ≤ modulus.value (point a).re) →
              ∀ start : κ → ℝ, O.SlowAfter start) := by
  obtain ⟨cc, hcc⟩ : ∃ cc, cc = Blueprint.complexify c := ⟨_, rfl⟩
  rw [← hcc] at fit
  obtain ⟨box, _, boxed, strips⟩ :=
    exists_targetStrips_ball c (near := ball cc (R / 2)) (R := R / 2) (by positivity) (fun _ h => by rwa [hcc])
  refine ⟨closedBall cc (3 * R / 4), isCompact_closedBall _ _,
    (closedBall_subset_ball (by linarith)).trans fit, fun keep K M E M0 E0 => ?_⟩
  set J := higherOrder keep K with hJ
  set P := higherPower keep K with hP
  have JP : J = P + K := rfl
  have hPk : keep + 1 ≤ P := by
    simp only [hP, higherPower]
    nlinarith
  obtain ⟨back, least, back0, back1, least0, serve⟩ := strips J M E M0 E0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ‖cc‖ + R / 2 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (J + 1).factorial * B / (back / 2) ^ (J + 1) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have C0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = E + C₁ := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = higherConstant keep K * G := ⟨_, rfl⟩
  have Kc0 : 0 ≤ Kc := by rw [hKc]; exact mul_nonneg (higherConstant_nonneg keep K) G0
  refine ⟨back, min least (min (back / 4) (min 1 (R / (4 * (Kc + 1))))), back0,
    lt_min least0 (lt_min (by positivity) (lt_min one_pos (by positivity))),
    fun κ point v target d nonreal low near bounded error jetsIn => ?_⟩
  have lowLeast (a : κ) : |(point a).im| ≤ least := (low a).trans (min_le_left _ _)
  have lowQuarter (a : κ) : |(point a).im| ≤ back / 4 := (low a).trans ((min_le_right _ _).trans (min_le_left _ _))
  have lowOne (a : κ) : |(point a).im| ≤ 1 :=
    (low a).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have lowK (a : κ) : |(point a).im| ≤ R / (4 * (Kc + 1)) :=
    (low a).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨O, width, range, target', jets, started, flat, flatAll⟩ := serve κ point v target nonreal lowLeast near
    bounded error
  have narrow : O.width ≤ 1 := by rw [width]; exact back1
  have valueBound (a : κ) : ∀ z ∈ interpolationStrip O.width, ‖O.value a z‖ ≤ B := by
    intro z hz
    have d := (mem_ball_iff_norm.mp (boxed (range a hz))).le
    have := norm_le_norm_add_norm_sub' (O.value a z) cc
    rw [hB]
    linarith
  let vertical (a : κ) (j : Fin r) : ℝ → ℂ := fun w => O.value a (((point a).re : ℂ) + Complex.I * w) j
  let δ (a : κ) (j : Fin r) (k : ℕ) : ℂ := if k = 0 then 0 else d a k j - realJet k (vertical a j) (point a).im
  have small (a : κ) (j : Fin r) (k : ℕ) (hk : k ≤ K) : ‖δ a j k‖ ≤ G * |(point a).im| ^ (P + 1) := by
    by_cases k0 : k = 0
    · simp only [δ, k0, if_true, norm_zero]
      positivity
    · simp only [δ, k0, if_false]
      have q := stripTests_verticalTaylor O a j J (point a).re (v := (point a).im)
        (by rw [width]; exact lowQuarter a) (valueBound a) k (by omega)
      rw [realTaylor_eq_jetLine fun e he => jets a e he j, width, ← hC₁] at q
      have pw : |(point a).im| ^ (J + 1 - k) ≤ |(point a).im| ^ (P + 1) :=
        pow_le_pow_of_le_one (abs_nonneg _) (lowOne a) (by omega)
      have hd := jetsIn a k (Nat.pos_of_ne_zero k0) hk j
      have x0 : 0 ≤ |(point a).im| ^ (P + 1) := by positivity
      calc ‖d a k j - realJet k (vertical a j) (point a).im‖ ≤
            ‖d a k j - realJet k (jetLine J (v a) j) (point a).im‖ +
            ‖realJet k (jetLine J (v a) j) (point a).im - realJet k (vertical a j) (point a).im‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖d a k j - realJet k (jetLine J (v a) j) (point a).im‖ +
            ‖realJet k (vertical a j) (point a).im - realJet k (jetLine J (v a) j) (point a).im‖ := by
            rw [norm_sub_rev (realJet k (jetLine J (v a) j) (point a).im)]
        _ ≤ E * |(point a).im| ^ (P + 1) + C₁ * |(point a).im| ^ (J + 1 - k) := add_le_add hd q
        _ ≤ E * |(point a).im| ^ (P + 1) + C₁ * |(point a).im| ^ (P + 1) := by gcongr
        _ = G * |(point a).im| ^ (P + 1) := by rw [hG]; ring
  let ψ := higherCorrections keep K point δ G G0 nonreal lowOne small
  have size (a : κ) : ψ.size a = Kc * |(point a).im| := by rw [hKc]; rfl
  have sizeSmall (a : κ) : ψ.size a ≤ R / 4 := by
    rw [size]
    have h := mul_le_mul_of_nonneg_left (lowK a) Kc0
    have q : Kc * (R / (4 * (Kc + 1))) ≤ R / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have onLine (a : κ) : ((point a).re : ℂ) + Complex.I * ((point a).im : ℂ) = point a := by
    rw [mul_comm]
    exact Complex.re_add_im _
  have vanish (a : κ) : ψ.value a (point a) = 0 := by
    funext j
    have h := higherCorrection_jets keep K (point a).re (nonreal a) (δ a j) (Nat.zero_le K)
    have h' : higherCorrection keep K (point a).re (point a).im
        (higherCoeff keep K (point a).re (point a).im (δ a j))
        (((point a).re : ℂ) + Complex.I * ((point a).im : ℂ)) = δ a j 0 := h
    rw [onLine a] at h'
    exact h'.trans (by simp [δ])
  have analyticO (a : κ) (j : Fin r) :
      AnalyticAt ℂ (fun z => O.value a z j) (((point a).re : ℂ) + Complex.I * ((point a).im : ℂ)) := by
    rw [onLine a]
    have h := (O.test 0 a).holomorphic (point a) (by rw [O.test_domain]; exact (target' a).1)
    rw [O.test_value] at h
    exact analyticAt_pi_iff.mp h j
  have verticalJet (a : κ) (j : Fin r) (p : ℕ) :
      realJet p (fun w : ℝ => (correctedStrips O ψ narrow).value a (((point a).re : ℂ) + Complex.I * w) j)
        (point a).im = realJet p (vertical a j) (point a).im +
          realJet p (fun w : ℝ => ψ.value a (((point a).re : ℂ) + Complex.I * w) j) (point a).im :=
    realJet_add_of_contDiffAt (f := vertical a j)
      (g := fun w : ℝ => ψ.value a (((point a).re : ℂ) + Complex.I * w) j)
      (contDiffAt_vertical_of_analyticAt (g := fun z => O.value a z j) _ (analyticO a j))
      (contDiffAt_vertical_of_analyticAt (g := fun z => ψ.value a z j) _
        ((differentiable_higherCorrection _ _ _ _ _).analyticAt _))
  refine ⟨correctedStrips O ψ narrow, fun a z hz => ?_, fun a => ⟨(target' a).1, ?_⟩, fun a e he j => ?_,
    fun a k k0 hk j => ?_, started, fun centre windows => ?_, ?_⟩
  · have hz' : z ∈ interpolationStrip O.width := hz
    have d := (mem_ball_iff_norm.mp (boxed (range a hz'))).le
    have im2 : |z.im| ≤ 2 := by
      have : |z.im| < O.width := hz'
      linarith
    have ψb := (ψ.norm_value_le a im2).trans (sizeSmall a)
    change O.value a z + ψ.value a z ∈ closedBall cc (3 * R / 4)
    rw [mem_closedBall_iff_norm]
    calc ‖O.value a z + ψ.value a z - cc‖ = ‖(O.value a z - cc) + ψ.value a z‖ := by congr 1; abel
      _ ≤ ‖O.value a z - cc‖ + ‖ψ.value a z‖ := norm_add_le _ _
      _ ≤ R / 2 + R / 4 := add_le_add d ψb
      _ = 3 * R / 4 := by ring
  · change O.value a (point a) + ψ.value a (point a) = target a
    rw [(target' a).2, vanish a, add_zero]
  · rw [correctedStrips_realJet O ψ narrow a j e (point a).re, jets a e (by omega) j]
    have z := higherCorrection_realJet_eq_zero keep K (point a).re (point a).im
      (higherCoeff keep K (point a).re (point a).im (δ a j)) he
    rw [show realJet e (fun s : ℝ => ψ.value a s j) (point a).re = 0 from z, add_zero]
  · have h : realJet k (fun w : ℝ => ψ.value a (((point a).re : ℂ) + Complex.I * w) j) (point a).im = δ a j k :=
      higherCorrection_jets keep K (point a).re (nonreal a) (δ a j) hk
    rw [verticalJet a j k, h]
    have k0' : k ≠ 0 := Nat.pos_iff_ne_zero.mp k0
    simp only [δ, k0', if_false]
    ring
  · refine slowAbout_correctedStrips narrow (flat centre windows) fun L => ?_
    obtain ⟨modulus, window⟩ := windows L
    refine ⟨⟨fun t => Kc * modulus.value t, fun t => mul_nonneg Kc0 (modulus.nonnegative t), by
      simpa using modulus.tends_zero.const_mul Kc⟩, fun a close => ?_⟩
    rw [size]
    exact mul_le_mul_of_nonneg_left (window a close).1 Kc0
  · rintro ⟨modulus, bound⟩ start
    refine slowAfter_correctedStrips narrow (flatAll ⟨modulus, bound⟩ start) ⟨⟨fun t => Kc * modulus.value t,
      fun t => mul_nonneg Kc0 (modulus.nonnegative t), by simpa using modulus.tends_zero.const_mul Kc⟩, fun a => ?_⟩
    rw [size]
    exact mul_le_mul_of_nonneg_left (bound a).1 Kc0

/-- Strip tests through targets whose vertical derivatives up to the order `K` are prescribed, close to those of the
Taylor polynomial of the real jets. The real jets up to `keep + 1` are those given. The box and the neighbourhood
depend on the given room only. With heights and jets at most one modulus at all points, the strips are slow after every
start. Source: `04-calculus.tex:46–57,660–664,695–786`. -/
theorem exists_higherJetTargetStrips (c : Space r) {near : Set (ComplexSpace r)} (opened : IsOpen near)
    (inside : Blueprint.complexify c ∈ near) :
    ∃ (box : Set (ComplexSpace r)) (N : Set (Space r)), IsCompact box ∧ box ⊆ near ∧ IsOpen N ∧ c ∈ N ∧
      ∀ (keep K : ℕ) (M E : ℝ), 0 < M → 0 ≤ E → ∃ back least : ℝ, 0 < back ∧ 0 < least ∧
        ∀ (κ : Type) (point : κ → ℂ) (v : κ → ℕ → Space r) (target : κ → ComplexSpace r)
          (d : κ → ℕ → ComplexSpace r),
          (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) → (∀ a, v a 0 ∈ N) →
          (∀ a e, 0 < e → e ≤ higherOrder keep K + 2 → ‖v a e‖ ≤ M) →
          (∀ a, ‖target a - (fun j => ∑ l ∈ Finset.range (higherOrder keep K + 2 + 1),
            (Complex.I * ((point a).im : ℂ)) ^ l / (l.factorial : ℂ) * (v a l j : ℂ))‖ ≤
              E * |(point a).im| ^ (higherOrder keep K + 3)) →
          (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d a k j - realJet k (jetLine (higherOrder keep K) (v a) j) (point a).im‖ ≤
            E * |(point a).im| ^ (higherPower keep K + 1)) →
          ∃ O : StripTests r c κ,
            (∀ a, MapsTo (O.value a) (interpolationStrip O.width) box) ∧
            (∀ a, point a ∈ interpolationStrip O.width ∧ O.value a (point a) = target a) ∧
            (∀ a e, e ≤ keep + 1 → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re = (v a e j : ℂ)) ∧
            (∀ a k, 0 < k → k ≤ K → ∀ j,
              realJet k (fun w : ℝ => O.value a (((point a).re : ℂ) + Complex.I * w) j) (point a).im = d a k j) ∧
            (∀ a, O.start a = (point a).re - back) ∧
            (∀ centre : κ → ℝ, (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - centre a| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ higherOrder keep K + 2 → ‖v a e‖ ≤ modulus.value (point a).re) →
              O.SlowAbout centre O.start) ∧
            ((∃ modulus : VanishingModulus, ∀ a, |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ higherOrder keep K + 2 → ‖v a e‖ ≤ modulus.value (point a).re) →
              ∀ start : κ → ℝ, O.SlowAfter start) := by
  obtain ⟨R, R0, fit⟩ := Metric.isOpen_iff.mp opened _ inside
  obtain ⟨box, compact, boxed, strips⟩ := exists_higherJetTargetStrips_ball c R0 fit
  have continuous : Continuous (Blueprint.complexify : Space r → ComplexSpace r) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  exact ⟨box, Blueprint.complexify ⁻¹' ball (Blueprint.complexify c) (R / 2 / 3), compact, boxed,
    isOpen_ball.preimage continuous, mem_ball_self (by positivity), strips⟩

#print axioms higherCorrections
#print axioms exists_higherJetTargetStrips_ball
#print axioms exists_higherJetTargetStrips

end Hilbert16.CleanRoom
