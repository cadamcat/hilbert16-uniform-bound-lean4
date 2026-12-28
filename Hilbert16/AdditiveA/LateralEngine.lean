import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.AbsorbExp
import Hilbert16.AdditiveA.Pending.AnchorGeometry
import Hilbert16.AdditiveA.Pending.ChainSum
import Hilbert16.AdditiveA.Pending.EntryAnalytic
import Hilbert16.AdditiveA.Pending.JetWeightBound
import Hilbert16.AdditiveA.Pending.JetWeighted
import Hilbert16.AdditiveA.Pending.NeighborBox
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Weighted amplitude jets of lateral entries by a change of anchor

At a working point `x = (z, w, a)` of the outer anchor `R`, amplitude jets of
an actual lateral entry are not estimated at the anchor `R` itself, whose
profile box is too small when `|w|` is small against `R`, but at the smaller
anchor `R̃ = min (R, A max (|w|, q))`: there Cauchy estimates on a polydisc
with per-slot radii cost only `R̃` to the radial weight of the word, and the
difference between the anchors `R̃` and `R` is a telescoping sum over a dyadic
chain of anchors whose neighbors differ by exponentially small amounts.
Source: `06-additive.tex:562–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

set_option maxHeartbeats 8000000 in
/-- Weighted jets of the difference between an actual lateral entry and an
anchor-independent analytic comparison family, from a bound on padded points
of the anchor `R̃ = min (R, A max (|w|, q))` and exponentially small
differences of neighboring anchors beyond `A max (|w|, q)`.
Source: `06-additive.tex:562–726`. -/
theorem anchored_jet_bound {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {ε ρ η : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 8) (hρ : 0 < ρ) (hρε : ρ ≤ ε * L.profileRadius / 2)
    (hη : 0 < η) (hηε : η ≤ ε * L.parameterRadius / 2) (N κ : ℝ) (hN : 0 ≤ N)
    (hκ : 1 / 8 ≤ κ) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : AdditiveASlowEntry) (g : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ)
      (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (A Bc Kn : ℝ)
      (word : List (Fin (S.slow.count + 1 + S.ordinaryDimension))),
      L.geometry.threshold < q → 4 * q < R → additiveAWorkingPoint L ρ η upper q R x →
      word.length ≤ D → 16 ≤ A → 0 ≤ Bc → 0 ≤ Kn →
      (∀ R₁ R₂ : ℝ, 4 * q < R₁ → R₁ ≤ R₂ → R₂ ≤ R →
        x.1 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
          L.geometry.tilt q R₁ upper →
        x.2.1 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
          L.geometry.tilt q R₁ upper →
        ∀ a, g upper q R₂ (x.1, x.2.1, a) = g upper q R₁ (x.1, x.2.1, a)) →
      (∀ R₁ : ℝ, 4 * q < R₁ → R₁ ≤ R → x.1 ∈ L.geometry.innerRoom upper q R₁ →
        x.2.1 ∈ L.geometry.domain upper q R₁ →
        AnalyticOnNhd ℂ (fun a => g upper q R₁ (x.1, x.2.1, a))
          (radialProfileBox S.slow (complexify S.parameterCenter) (ε * L.profileRadius)
            (ε * L.parameterRadius) R₁)) →
      (∀ a, (x.1, x.2.1, a) ∈ lateralCore L ε (min (L.geometry.padding / 2) (1 / 2)) upper q
          (min R (A * max ‖x.2.1‖ q)) →
        ‖L.entry e upper q (min R (A * max ‖x.2.1‖ q)) (x.1, x.2.1, a) -
          g upper q (min R (A * max ‖x.2.1‖ q)) (x.1, x.2.1, a)‖ ≤ Bc) →
      (∀ R₁ R₂ : ℝ, 4 * q < R₁ → A * max ‖x.2.1‖ q ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
        x.1 ∈ L.geometry.innerRoom upper q R₁ →
        x.2.1 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
          L.geometry.tilt q R₁ upper →
        ∀ a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
          L.parameterRadius R₂,
        ‖L.entry e upper q R₂ (x.1, x.2.1, a) - L.entry e upper q R₁ (x.1, x.2.1, a)‖ ≤
          Kn * R₁ ^ N * Real.exp (-κ * R₁)) →
      ‖complexProfileJet word (fun a => L.entry e upper q R (x.1, x.2.1, a) -
          g upper q R (x.1, x.2.1, a)) x.2.2‖ ≤
        Bc * (max 1 (D / min (ε * L.profileRadius / 2) (ε * L.parameterRadius / 2))) ^ D *
            (A * max ‖x.2.1‖ q) ^ (radialJetWeight S.slow word : ℝ) +
          C * Kn * Real.exp (-(κ / 2) * (A * max ‖x.2.1‖ q)) := by
  classical
  set G := L.geometry with hG
  set ρL := L.profileRadius with hρL
  set ηL := L.parameterRadius with hηL
  have hρL0 : 0 < ρL := L.profileRadius_positive
  have hηL0 : 0 < ηL := L.parameterRadius_positive
  set W := profileWeightSum S.slow with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set m₂ := min (ρL / 2) (ηL / 2) with hm₂
  have hm₂0 : 0 < m₂ := lt_min (by positivity) (by positivity)
  obtain ⟨Cabs, hCabs, habs⟩ := exists_rpow_mul_exp_le (N + W * D) κ (by positivity)
    (by linarith)
  set C₁ : ℝ := (max 1 (D / m₂)) ^ D * 2 ^ (W * D) * Cabs with hC₁
  have hC₁0 : 0 < C₁ := by
    have : 0 < max 1 (D / m₂) := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  refine ⟨2 * C₁, by positivity, ?_⟩
  intro e g upper q R x A Bc Kn word hq hR hx hD hA hBc hKn hganchor hgan hcore hneigh
  obtain ⟨z, w, a₀⟩ := x
  simp only at hganchor hgan hcore hneigh ⊢
  obtain ⟨⟨hzR, hwdom, ha₀⟩, hwR, hballR⟩ := hx
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  set mx := max ‖w‖ q with hmx
  have hmxq : q ≤ mx := le_max_right _ _
  have hmxw : ‖w‖ ≤ mx := le_max_left _ _
  set Rt := min R (A * mx) with hRt
  have hRtR : Rt ≤ R := min_le_left _ _
  have hAmx : 16 * q ≤ A * mx := by nlinarith
  have hRt4 : 4 * q < Rt := lt_min hR (by linarith)
  have hRt1 : 1 ≤ Rt := by linarith
  have hsmallRt : Rt = R ∨ 2 * ‖w‖ ≤ Rt := by
    rcases le_total R (A * mx) with h | h
    · left; exact min_eq_left h
    · right; rw [hRt, min_eq_right h]; nlinarith [norm_nonneg w]
  obtain ⟨hzRt, hwRt, hballRt⟩ := anchor_change_geometry G hq1 hRt4 hRtR hzR hwR hballR hsmallRt
  set n := word.length with hn
  have hwt := radialJetWeight_bounds S.slow word
  set wt : ℝ := (radialJetWeight S.slow word : ℝ) with hwtdef
  have hwtW : wt ≤ W * D := hwt.2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hW0)
  -- monotonicity of the profile boxes
  have hboxρ : ∀ (ρ₁ ρ₂ η₁ η₂ R₁ : ℝ), ρ₁ ≤ ρ₂ → η₁ ≤ η₂ →
      radialProfileBox S.slow (complexify S.parameterCenter) ρ₁ η₁ R₁ ⊆
        radialProfileBox S.slow (complexify S.parameterCenter) ρ₂ η₂ R₁ :=
    fun ρ₁ ρ₂ η₁ η₂ R₁ h1 h2 y hy => ⟨lt_of_lt_of_le hy.1 h1, lt_of_lt_of_le hy.2 h2⟩
  have hboxR : ∀ (ρ₁ η₁ R₁ R₂ : ℝ), 0 < ρ₁ → 0 < η₁ → 1 ≤ R₁ → R₁ ≤ R₂ →
      radialProfileBox S.slow (complexify S.parameterCenter) ρ₁ η₁ R₂ ⊆
        radialProfileBox S.slow (complexify S.parameterCenter) ρ₁ η₁ R₁ :=
    fun ρ₁ η₁ R₁ R₂ h1 h2 h3 h4 => (neighbor_box_facts S h1 h2 h3 h4).1
  have hopen : ∀ ρ₁ η₁ R₁ : ℝ,
      IsOpen (radialProfileBox S.slow (complexify S.parameterCenter) ρ₁ η₁ R₁) :=
    fun ρ₁ η₁ R₁ => Hilbert16.AdditivePrimitives.isOpen_radialProfileBox (S := S.slow) _ _ _ _
  have hε1 : ε ≤ 1 := by linarith
  have hερ : ρ < ε * ρL := by nlinarith
  have hεη : η < ε * ηL := by nlinarith
  have ha₀Rt : a₀ ∈ radialProfileBox S.slow (complexify S.parameterCenter) (ε * ρL) (ε * ηL) Rt :=
    hboxR _ _ _ _ (by positivity) (by positivity) hRt1 hRtR
      (hboxρ _ _ _ _ _ hερ.le hεη.le ha₀)
  -- analyticity of the entries in the amplitudes
  have hentry : ∀ R₁ : ℝ, 4 * q < R₁ → z ∈ G.innerRoom upper q R₁ → w ∈ G.domain upper q R₁ →
      AnalyticOnNhd ℂ (fun a => L.entry e upper q R₁ (z, w, a))
        (radialProfileBox S.slow (complexify S.parameterCenter) ρL ηL R₁) := by
    intro R₁ hR₁ hz₁ hw₁ a ha
    have h := entry_analytic L e upper q R₁ hq hR₁ (z, w, a) ⟨hz₁, hw₁, ha⟩
    have hmap : AnalyticAt ℂ (fun a' : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) =>
        ((z, w, a') : AdditiveLateralPoint S)) a :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    exact AnalyticAt.comp (g := L.entry e upper q R₁)
      (f := fun a' => ((z, w, a') : AdditiveLateralPoint S)) h hmap
  have hpolydom : ∀ R₁ : ℝ, additivePolygon G.factor G.slope G.obstacle G.tilt q R₁ upper ⊆
      G.domain upper q R₁ := fun R₁ ζ h => Set.mem_union_left _ (Set.mem_union_left _ h)
  -- the core part at the anchor `Rt`
  set φ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) → ℂ :=
    fun a => L.entry e upper q Rt (z, w, a) - g upper q Rt (z, w, a) with hφdef
  have hρ' : 0 < ε * ρL - ρ := by linarith
  have hη' : 0 < ε * ηL - η := by linarith
  have hφan : AnalyticOnNhd ℂ φ
      (radialProfileBox S.slow (complexify S.parameterCenter) (ρ + (ε * ρL - ρ))
        (η + (ε * ηL - η)) Rt) := by
    rw [add_sub_cancel, add_sub_cancel]
    intro a ha
    have h1 := hentry Rt hRt4 hzRt (hpolydom Rt hwRt) a
      (hboxρ _ _ _ _ _ (by nlinarith) (by nlinarith) ha)
    exact h1.sub (hgan Rt hRt4 hRtR hzRt (hpolydom Rt hwRt) a ha)
  have hφB : ∀ a ∈ radialProfileBox S.slow (complexify S.parameterCenter) (ρ + (ε * ρL - ρ))
      (η + (ε * ηL - η)) Rt, ‖φ a‖ ≤ Bc := by
    rw [add_sub_cancel, add_sub_cancel]
    intro a ha
    exact hcore a ⟨hzRt, hwRt, hballRt, ha⟩
  have hcorejet := jet_le_weighted S hρ' hη' hRt1 hRtR hφan hφB ha₀ word
  -- the comparison family is the same at both anchors
  have hgeq : ∀ a, g upper q R (z, w, a) = g upper q Rt (z, w, a) :=
    hganchor Rt R hRt4 hRtR le_rfl hzRt.1 hwRt
  -- the chain from `Rt` to `R`
  set Φ : ℝ → ℂ := fun R' =>
    complexProfileJet word (fun a => L.entry e upper q R' (z, w, a)) a₀ with hΦdef
  have hchain : ‖Φ R - Φ Rt‖ ≤ 2 * C₁ * Kn * Real.exp (-(κ / 2) * (A * mx)) := by
    rcases le_total R (A * mx) with hle | hle
    · have heq : Rt = R := min_eq_left hle
      rw [heq, sub_self, norm_zero]; positivity
    have hRtA : Rt = A * mx := min_eq_right hle
    have hstep : ∀ R₁ R₂ : ℝ, Rt ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ → R₂ ≤ R →
        ‖Φ R₂ - Φ R₁‖ ≤ C₁ * Kn * Real.exp (-(κ / 2) * R₁) := by
      intro R₁ R₂ h1 h2 h3 h4
      have hR₁4 : 4 * q < R₁ := lt_of_lt_of_le hRt4 h1
      have hR₂4 : 4 * q < R₂ := lt_of_lt_of_le hR₁4 h2
      have hR₁1 : 1 ≤ R₁ := by linarith
      have hR₁R : R₁ ≤ R := h2.trans h4
      have h2w : 2 * ‖w‖ ≤ R₁ := by
        rw [hRtA] at h1; nlinarith [norm_nonneg w]
      obtain ⟨hz₁, hw₁, -⟩ := anchor_change_geometry G hq1 hR₁4 hR₁R hzR hwR hballR (Or.inr h2w)
      obtain ⟨hz₂, hw₂, -⟩ := anchor_change_geometry G hq1 hR₂4 h4 hzR hwR hballR
        (Or.inr (by linarith))
      have hmem : a₀ ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρL ηL R₂ :=
        hboxR _ _ _ _ hρL0 hηL0 (by linarith) h4
          (hboxρ _ _ _ _ _ (by nlinarith) (by nlinarith) ha₀)
      have hsub := Hilbert16.AdditivePrimitives.complexProfileJet_sub (hopen ρL ηL R₂)
        (hentry R₂ hR₂4 hz₂ (hpolydom R₂ hw₂))
        (fun a ha => hentry R₁ hR₁4 hz₁ (hpolydom R₁ hw₁) a
          (hboxR _ _ _ _ hρL0 hηL0 hR₁1 h2 ha)) word hmem
      have hρ'' : 0 < ρL - ρ := by nlinarith
      have hη'' : 0 < ηL - η := by nlinarith
      have hdan : AnalyticOnNhd ℂ (fun a => L.entry e upper q R₂ (z, w, a) -
          L.entry e upper q R₁ (z, w, a))
          (radialProfileBox S.slow (complexify S.parameterCenter) (ρ + (ρL - ρ))
            (η + (ηL - η)) R₂) := by
        rw [add_sub_cancel, add_sub_cancel]
        intro a ha
        exact (hentry R₂ hR₂4 hz₂ (hpolydom R₂ hw₂) a ha).sub
          (hentry R₁ hR₁4 hz₁ (hpolydom R₁ hw₁) a (hboxR _ _ _ _ hρL0 hηL0 hR₁1 h2 ha))
      have hdB : ∀ a ∈ radialProfileBox S.slow (complexify S.parameterCenter) (ρ + (ρL - ρ))
          (η + (ηL - η)) R₂, ‖L.entry e upper q R₂ (z, w, a) - L.entry e upper q R₁ (z, w, a)‖ ≤
            Kn * R₁ ^ N * Real.exp (-κ * R₁) := by
        rw [add_sub_cancel, add_sub_cancel]
        intro a ha
        exact hneigh R₁ R₂ hR₁4 (by rw [hRtA] at h1; exact h1) h2 h3 hz₁ hw₁ a ha
      have hj := jet_le_weighted S hρ'' hη'' (by linarith) h4 hdan hdB ha₀ word
      simp only [hΦdef]
      rw [← hsub]
      refine hj.trans ?_
      -- numeric bookkeeping
      have hmin : m₂ ≤ min (ρL - ρ) (ηL - η) :=
        le_min ((min_le_left _ _).trans (by nlinarith)) ((min_le_right _ _).trans (by nlinarith))
      have hnm : ((n : ℝ) / min (ρL - ρ) (ηL - η)) ^ n ≤ (max 1 (D / m₂)) ^ D := by
        have h0 : 0 ≤ (n : ℝ) / min (ρL - ρ) (ηL - η) := by positivity
        have h1' : (n : ℝ) / min (ρL - ρ) (ηL - η) ≤ max 1 (D / m₂) := by
          refine le_trans ?_ (le_max_right _ _)
          exact div_le_div₀ (by positivity) (by exact_mod_cast hD) hm₂0 hmin
        calc ((n : ℝ) / min (ρL - ρ) (ηL - η)) ^ n ≤ (max 1 (D / m₂)) ^ n :=
              pow_le_pow_left₀ h0 h1' n
          _ ≤ (max 1 (D / m₂)) ^ D := pow_le_pow_right₀ (le_max_left _ _) hD
      have hR₂w : R₂ ^ wt ≤ 2 ^ (W * D) * R₁ ^ (W * D) := by
        calc R₂ ^ wt ≤ R₂ ^ (W * D) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hwtW
          _ ≤ (2 * R₁) ^ (W * D) :=
              Real.rpow_le_rpow (by linarith) h3 (by positivity)
          _ = 2 ^ (W * D) * R₁ ^ (W * D) := by
              rw [Real.mul_rpow (by norm_num) (by linarith)]
      have hab := habs R₁ hR₁1
      have hRN : R₁ ^ N * R₁ ^ (W * D) = R₁ ^ (N + W * D) := by
        rw [← Real.rpow_add (by linarith)]
      have he : -(κ / 2) * R₁ = -(κ / 2 * R₁) := by ring
      calc Kn * R₁ ^ N * Real.exp (-κ * R₁) *
            ((n : ℝ) / min (ρL - ρ) (ηL - η)) ^ n * R₂ ^ wt
          ≤ Kn * R₁ ^ N * Real.exp (-κ * R₁) * (max 1 (D / m₂)) ^ D *
              (2 ^ (W * D) * R₁ ^ (W * D)) := by
            gcongr
            exact Real.rpow_nonneg (by linarith) _
        _ = Kn * (max 1 (D / m₂)) ^ D * 2 ^ (W * D) *
              (R₁ ^ (N + W * D) * Real.exp (-(κ * R₁))) := by
            rw [← hRN]; ring_nf
        _ ≤ Kn * (max 1 (D / m₂)) ^ D * 2 ^ (W * D) * (Cabs * Real.exp (-(κ / 2 * R₁))) := by
            gcongr
        _ = C₁ * Kn * Real.exp (-(κ / 2) * R₁) := by rw [hC₁, he]; ring
    have ht := chain_telescope (Φ := Φ) (R₀ := Rt) (R := R) (A := C₁ * Kn) (κ := κ / 2)
      (by linarith) hRtR (by positivity) (by linarith) hstep
    refine ht.trans ?_
    have hsmall : Real.exp (-(κ / 2) * Rt) ≤ 1 / 2 := by
      have h1 : 1 ≤ κ / 2 * Rt := by nlinarith
      calc Real.exp (-(κ / 2) * Rt) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          rw [Real.exp_neg]
          rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith
    rw [div_le_iff₀ (by linarith), ← hRtA]
    have h0 : 0 ≤ C₁ * Kn * Real.exp (-(κ / 2) * Rt) := by positivity
    nlinarith
  -- assemble
  have hsplit : complexProfileJet word (fun a => L.entry e upper q R (z, w, a) -
        g upper q R (z, w, a)) a₀ =
      complexProfileJet word φ a₀ + (Φ R - Φ Rt) := by
    have hRmem : a₀ ∈ radialProfileBox S.slow (complexify S.parameterCenter) (ε * ρL) (ε * ηL) R :=
      hboxρ _ _ _ _ _ hερ.le hεη.le ha₀
    have hgR := hgan R hR le_rfl hzR hwdom
    have h1 := Hilbert16.AdditivePrimitives.complexProfileJet_sub (hopen (ε * ρL) (ε * ηL) R)
      (fun a ha => hentry R hR hzR hwdom a (hboxρ _ _ _ _ _ (by nlinarith) (by nlinarith) ha))
      hgR word hRmem
    have h2 := Hilbert16.AdditivePrimitives.complexProfileJet_sub (hopen (ε * ρL) (ε * ηL) Rt)
      (fun a ha => hentry Rt hRt4 hzRt (hpolydom Rt hwRt) a
        (hboxρ _ _ _ _ _ (by nlinarith) (by nlinarith) ha))
      (hgan Rt hRt4 hRtR hzRt (hpolydom Rt hwRt)) word ha₀Rt
    have hgfun : (fun a => g upper q R (z, w, a)) = (fun a => g upper q Rt (z, w, a)) :=
      funext hgeq
    rw [h1, hφdef, h2, hgfun]
    simp only [hΦdef]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ hchain)
  refine hcorejet.trans ?_
  have hmin1 : min (ε * ρL / 2) (ε * ηL / 2) ≤ min (ε * ρL - ρ) (ε * ηL - η) :=
    le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
  have hm10 : 0 < min (ε * ρL / 2) (ε * ηL / 2) := lt_min (by positivity) (by positivity)
  have hnm : ((n : ℝ) / min (ε * ρL - ρ) (ε * ηL - η)) ^ n ≤
      (max 1 (D / min (ε * ρL / 2) (ε * ηL / 2))) ^ D := by
    have h0 : 0 ≤ (n : ℝ) / min (ε * ρL - ρ) (ε * ηL - η) := by positivity
    have h1' : (n : ℝ) / min (ε * ρL - ρ) (ε * ηL - η) ≤
        max 1 (D / min (ε * ρL / 2) (ε * ηL / 2)) := by
      refine le_trans ?_ (le_max_right _ _)
      exact div_le_div₀ (by positivity) (by exact_mod_cast hD) hm10 hmin1
    calc ((n : ℝ) / min (ε * ρL - ρ) (ε * ηL - η)) ^ n ≤
          (max 1 (D / min (ε * ρL / 2) (ε * ηL / 2))) ^ n := pow_le_pow_left₀ h0 h1' n
      _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hD
  have hRtw : Rt ^ wt ≤ (A * mx) ^ wt :=
    Real.rpow_le_rpow (by linarith) (min_le_right _ _) hwt.1
  calc Bc * ((n : ℝ) / min (ε * ρL - ρ) (ε * ηL - η)) ^ n * Rt ^ wt
      ≤ Bc * (max 1 (D / min (ε * ρL / 2) (ε * ηL / 2))) ^ D * (A * mx) ^ wt := by
        gcongr
    _ = _ := rfl

end Hilbert16.AdditiveA
