import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.PowerSpecData
/-!
# Uniform bounds for slow profiles

A slow profile is an amplitude times a rational power of a clock ratio.
On positive clocks each coordinate is bounded by the amplitude norm times
a rational-power factor; finiteness gives a uniform factor. These bounds
feed the boundedness of profile-built fields.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint
open scoped Topology

variable {n : ℕ}

/-- Per-coordinate slow-profile bound. -/
theorem slowProfiles_coord_le (S : SlowProfileList) (q Q w : ℝ) (χ : Space S.count)
    (hq : 0 < q) (hQ : 0 < Q) (hw : 0 < w) (j : Fin S.count) :
    |slowProfiles S q Q w χ j| ≤ ‖χ‖ *
      max (Real.rpow (w / q) (S.exponent j : ℝ)) (Real.rpow (w / Q) (S.exponent j : ℝ)) := by
  have hchi : |χ j| ≤ ‖χ‖ := by
    have h := norm_le_pi_norm χ j
    rwa [Real.norm_eq_abs] at h
  have hrpos : 0 ≤ Real.rpow (if S.exponent j < 0 then w / q else w / Q) (S.exponent j : ℝ) := by
    refine Real.rpow_nonneg ?_ _
    by_cases h : S.exponent j < 0
    · rw [if_pos h]
      exact div_nonneg hw.le hq.le
    · rw [if_neg h]
      exact div_nonneg hw.le hQ.le
  have hrle : Real.rpow (if S.exponent j < 0 then w / q else w / Q) (S.exponent j : ℝ) ≤
      max (Real.rpow (w / q) (S.exponent j : ℝ)) (Real.rpow (w / Q) (S.exponent j : ℝ)) := by
    by_cases h : S.exponent j < 0
    · rw [if_pos h]
      exact le_max_left _ _
    · rw [if_neg h]
      exact le_max_right _ _
  have heq : slowProfiles S q Q w χ j =
      χ j * Real.rpow (if S.exponent j < 0 then w / q else w / Q) (S.exponent j : ℝ) := rfl
  rw [heq, abs_mul, abs_of_nonneg hrpos]
  exact mul_le_mul hchi hrle hrpos (norm_nonneg _)

/-- Uniform slow-profile bound over the family. -/
theorem slowProfiles_bounded (S : SlowProfileList) (q Q w : ℝ) (χ : Space S.count)
    (hq : 0 < q) (hQ : 0 < Q) (hw : 0 < w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, |slowProfiles S q Q w χ j| ≤ ‖χ‖ * M := by
  by_cases hcount : S.count = 0
  · refine ⟨0, le_rfl, fun j => ?_⟩
    simp only [hcount] at j
    exact j.elim0
  · have hpos : 0 < S.count := Nat.pos_of_ne_zero hcount
    have hH : (Finset.univ : Finset (Fin S.count)).Nonempty :=
      ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.sup' hH (fun j => max (Real.rpow (w / q) (S.exponent j : ℝ))
      (Real.rpow (w / Q) (S.exponent j : ℝ))), ?_, ?_⟩
    · have hnn : 0 ≤ max (Real.rpow (w / q) (S.exponent (⟨0, hpos⟩ : Fin S.count) : ℝ))
          (Real.rpow (w / Q) (S.exponent (⟨0, hpos⟩ : Fin S.count) : ℝ)) :=
        le_max_of_le_left (Real.rpow_pos_of_pos (div_pos hw hq) _).le
      exact le_trans hnn (Finset.le_sup' (fun j => max (Real.rpow (w / q)
        (S.exponent j : ℝ)) (Real.rpow (w / Q) (S.exponent j : ℝ))) (Finset.mem_univ _))
    · intro j
      have hle := slowProfiles_coord_le S q Q w χ hq hQ hw j
      have hsup : max (Real.rpow (w / q) (S.exponent j : ℝ))
          (Real.rpow (w / Q) (S.exponent j : ℝ)) ≤
          Finset.univ.sup' hH (fun j => max (Real.rpow (w / q) (S.exponent j : ℝ))
            (Real.rpow (w / Q) (S.exponent j : ℝ))) :=
        Finset.le_sup' (fun j => max (Real.rpow (w / q) (S.exponent j : ℝ))
          (Real.rpow (w / Q) (S.exponent j : ℝ))) (Finset.mem_univ j)
      exact le_trans hle (mul_le_mul_of_nonneg_left hsup (norm_nonneg _))

/-- Per-coordinate left-charge-profile bound. -/
theorem leftProfiles_coord_le (E : ChargeList) (β : Fin E.count → ℚ)
    (q δ w : ℝ) (S : ℝ) (amps : Space E.count)
    (hq : 0 < q) (hw : 0 < w)
    (hact : |action q δ w - q| ≤ S) (j : Fin E.count) :
    |additiveLeftProfiles E β q δ w amps j| ≤ ‖amps‖ *
      (Real.rpow (w / q) (β j : ℝ) *
        Real.exp ((E.weight j : ℝ) * S)) := by
  have hchi : |amps j| ≤ ‖amps‖ := by
    have h := norm_le_pi_norm amps j
    rwa [Real.norm_eq_abs] at h
  have hwpos : 0 ≤ (E.weight j : ℝ) := Nat.cast_nonneg _
  have hrpos : 0 ≤ Real.rpow (w / q) (β j : ℝ) :=
    Real.rpow_nonneg (div_nonneg hw.le hq.le) _
  have hexp : Real.exp (-((E.weight j : ℝ)) * (action q δ w - q)) ≤
      Real.exp ((E.weight j : ℝ) * S) := by
    apply Real.exp_le_exp.mpr
    have habs : -(action q δ w - q) ≤ S :=
      le_trans (neg_le_abs _) hact
    calc -((E.weight j : ℝ)) * (action q δ w - q)
        = (E.weight j : ℝ) * (-(action q δ w - q)) := by ring
      _ ≤ (E.weight j : ℝ) * S :=
          mul_le_mul_of_nonneg_left habs hwpos
  have heq : additiveLeftProfiles E β q δ w amps j =
      amps j * Real.rpow (w / q) (β j : ℝ) *
        Real.exp (-((E.weight j : ℝ)) * (action q δ w - q)) := rfl
  have h12 : |amps j| * Real.rpow (w / q) (β j : ℝ) ≤
      ‖amps‖ * Real.rpow (w / q) (β j : ℝ) :=
    mul_le_mul hchi le_rfl hrpos (norm_nonneg _)
  calc |additiveLeftProfiles E β q δ w amps j|
      = (|amps j| * Real.rpow (w / q) (β j : ℝ)) *
        Real.exp (-((E.weight j : ℝ)) * (action q δ w - q)) := by
        rw [heq, abs_mul, abs_mul, abs_of_nonneg hrpos,
          abs_of_nonneg (Real.exp_pos _).le]
    _ ≤ (‖amps‖ * Real.rpow (w / q) (β j : ℝ)) *
        Real.exp ((E.weight j : ℝ) * S) :=
        mul_le_mul h12 hexp (Real.exp_pos _).le
          (mul_nonneg (norm_nonneg _) hrpos)
    _ = ‖amps‖ * (Real.rpow (w / q) (β j : ℝ) *
        Real.exp ((E.weight j : ℝ) * S)) := by ring

/-- Per-coordinate right-charge-profile bound. -/
theorem rightProfiles_coord_le (H : ChargeList) (ν : Fin H.count → ℚ)
    (q Q δ w : ℝ) (S : ℝ) (amps : Space H.count)
    (hQ : 0 < Q) (hw : 0 < w)
    (hact : |Q - action q δ w| ≤ S) (j : Fin H.count) :
    |additiveRightProfiles H ν q Q δ w amps j| ≤ ‖amps‖ *
      (Real.rpow (w / Q) (ν j : ℝ) *
        Real.exp ((H.weight j : ℝ) * S)) := by
  have hchi : |amps j| ≤ ‖amps‖ := by
    have h := norm_le_pi_norm amps j
    rwa [Real.norm_eq_abs] at h
  have hwpos : 0 ≤ (H.weight j : ℝ) := Nat.cast_nonneg _
  have hrpos : 0 ≤ Real.rpow (w / Q) (ν j : ℝ) :=
    Real.rpow_nonneg (div_nonneg hw.le hQ.le) _
  have hexp : Real.exp (-((H.weight j : ℝ)) * (Q - action q δ w)) ≤
      Real.exp ((H.weight j : ℝ) * S) := by
    apply Real.exp_le_exp.mpr
    have habs : -(Q - action q δ w) ≤ S :=
      le_trans (neg_le_abs _) hact
    calc -((H.weight j : ℝ)) * (Q - action q δ w)
        = (H.weight j : ℝ) * (-(Q - action q δ w)) := by ring
      _ ≤ (H.weight j : ℝ) * S :=
          mul_le_mul_of_nonneg_left habs hwpos
  have heq : additiveRightProfiles H ν q Q δ w amps j =
      amps j * Real.rpow (w / Q) (ν j : ℝ) *
        Real.exp (-((H.weight j : ℝ)) * (Q - action q δ w)) := rfl
  have h12 : |amps j| * Real.rpow (w / Q) (ν j : ℝ) ≤
      ‖amps‖ * Real.rpow (w / Q) (ν j : ℝ) :=
    mul_le_mul hchi le_rfl hrpos (norm_nonneg _)
  calc |additiveRightProfiles H ν q Q δ w amps j|
      = (|amps j| * Real.rpow (w / Q) (ν j : ℝ)) *
        Real.exp (-((H.weight j : ℝ)) * (Q - action q δ w)) := by
        rw [heq, abs_mul, abs_mul, abs_of_nonneg hrpos,
          abs_of_nonneg (Real.exp_pos _).le]
    _ ≤ (‖amps‖ * Real.rpow (w / Q) (ν j : ℝ)) *
        Real.exp ((H.weight j : ℝ) * S) :=
        mul_le_mul h12 hexp (Real.exp_pos _).le
          (mul_nonneg (norm_nonneg _) hrpos)
    _ = ‖amps‖ * (Real.rpow (w / Q) (ν j : ℝ) *
        Real.exp ((H.weight j : ℝ) * S)) := by ring

/-- Uniform left-charge-profile bound over the family. -/
theorem leftProfiles_bounded (E : ChargeList) (β : Fin E.count → ℚ)
    (q δ w : ℝ) (S : ℝ) (amps : Space E.count)
    (hq : 0 < q) (hw : 0 < w)
    (hact : |action q δ w - q| ≤ S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, |additiveLeftProfiles E β q δ w amps j| ≤ ‖amps‖ * M := by
  by_cases hcount : E.count = 0
  · refine ⟨0, le_rfl, fun j => ?_⟩
    simp only [hcount] at j
    exact j.elim0
  · have hpos : 0 < E.count := Nat.pos_of_ne_zero hcount
    have hH : (Finset.univ : Finset (Fin E.count)).Nonempty :=
      ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.sup' hH (fun j => Real.rpow (w / q) (β j : ℝ) *
      Real.exp ((E.weight j : ℝ) * S)), ?_, ?_⟩
    · have hnn : 0 ≤ Real.rpow (w / q) (β (⟨0, hpos⟩ : Fin E.count) : ℝ) *
          Real.exp ((E.weight (⟨0, hpos⟩ : Fin E.count) : ℝ) * S) :=
        mul_nonneg (Real.rpow_nonneg (div_nonneg hw.le hq.le) _)
          (Real.exp_pos _).le
      exact le_trans hnn (Finset.le_sup' (fun j => Real.rpow (w / q) (β j : ℝ) *
        Real.exp ((E.weight j : ℝ) * S)) (Finset.mem_univ _))
    · intro j
      have hle := leftProfiles_coord_le E β q δ w S amps hq hw hact j
      have hsup : Real.rpow (w / q) (β j : ℝ) * Real.exp ((E.weight j : ℝ) * S) ≤
          Finset.univ.sup' hH (fun j => Real.rpow (w / q) (β j : ℝ) *
            Real.exp ((E.weight j : ℝ) * S)) :=
        Finset.le_sup' (fun j => Real.rpow (w / q) (β j : ℝ) *
          Real.exp ((E.weight j : ℝ) * S)) (Finset.mem_univ j)
      calc |additiveLeftProfiles E β q δ w amps j|
          ≤ ‖amps‖ * (Real.rpow (w / q) (β j : ℝ) *
            Real.exp ((E.weight j : ℝ) * S)) := hle
        _ ≤ ‖amps‖ * Finset.univ.sup' hH (fun j => Real.rpow (w / q) (β j : ℝ) *
            Real.exp ((E.weight j : ℝ) * S)) :=
            mul_le_mul_of_nonneg_left hsup (norm_nonneg _)

/-- Uniform right-charge-profile bound over the family. -/
theorem rightProfiles_bounded (H : ChargeList) (ν : Fin H.count → ℚ)
    (q Q δ w : ℝ) (S : ℝ) (amps : Space H.count)
    (hQ : 0 < Q) (hw : 0 < w)
    (hact : |Q - action q δ w| ≤ S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, |additiveRightProfiles H ν q Q δ w amps j| ≤ ‖amps‖ * M := by
  by_cases hcount : H.count = 0
  · refine ⟨0, le_rfl, fun j => ?_⟩
    simp only [hcount] at j
    exact j.elim0
  · have hpos : 0 < H.count := Nat.pos_of_ne_zero hcount
    have hH : (Finset.univ : Finset (Fin H.count)).Nonempty :=
      ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.sup' hH (fun j => Real.rpow (w / Q) (ν j : ℝ) *
      Real.exp ((H.weight j : ℝ) * S)), ?_, ?_⟩
    · have hnn : 0 ≤ Real.rpow (w / Q) (ν (⟨0, hpos⟩ : Fin H.count) : ℝ) *
          Real.exp ((H.weight (⟨0, hpos⟩ : Fin H.count) : ℝ) * S) :=
        mul_nonneg (Real.rpow_nonneg (div_nonneg hw.le hQ.le) _)
          (Real.exp_pos _).le
      exact le_trans hnn (Finset.le_sup' (fun j => Real.rpow (w / Q) (ν j : ℝ) *
        Real.exp ((H.weight j : ℝ) * S)) (Finset.mem_univ _))
    · intro j
      have hle := rightProfiles_coord_le H ν q Q δ w S amps hQ hw hact j
      have hsup : Real.rpow (w / Q) (ν j : ℝ) * Real.exp ((H.weight j : ℝ) * S) ≤
          Finset.univ.sup' hH (fun j => Real.rpow (w / Q) (ν j : ℝ) *
            Real.exp ((H.weight j : ℝ) * S)) :=
        Finset.le_sup' (fun j => Real.rpow (w / Q) (ν j : ℝ) *
          Real.exp ((H.weight j : ℝ) * S)) (Finset.mem_univ j)
      calc |additiveRightProfiles H ν q Q δ w amps j|
          ≤ ‖amps‖ * (Real.rpow (w / Q) (ν j : ℝ) *
            Real.exp ((H.weight j : ℝ) * S)) := hle
        _ ≤ ‖amps‖ * Finset.univ.sup' hH (fun j => Real.rpow (w / Q) (ν j : ℝ) *
            Real.exp ((H.weight j : ℝ) * S)) :=
            mul_le_mul_of_nonneg_left hsup (norm_nonneg _)

/-- Real power of an analytic base is analytic at points where the base is
positive. -/
theorem analyticAt_rpow_comp (e : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) :
    AnalyticAt ℝ (fun x => Real.rpow (f x) e) x := by
  have hlog : AnalyticAt ℝ (fun x => Real.log (f x)) x :=
    (analyticAt_log hpos).comp hf
  have hmul : AnalyticAt ℝ (fun x => Real.log (f x) * e) x :=
    hlog.mul analyticAt_const
  have hexp : AnalyticAt ℝ (fun x => Real.exp (Real.log (f x) * e)) x :=
    AnalyticAt.rexp hmul
  rw [← analyticWithinAt_univ]
  refine AnalyticWithinAt.congr_of_eventuallyEq hexp.analyticWithinAt ?_ ?_
  · rw [nhdsWithin_univ]
    have hpos' : ∀ᶠ y in 𝓝 x, 0 < f y :=
      hf.continuousAt.eventually (Ioi_mem_nhds hpos)
    filter_upwards [hpos'] with y hy
    exact Real.rpow_def_of_pos hy _
  · exact Real.rpow_def_of_pos hpos _

/-- Slow profiles are analytic at positive clocks. -/
theorem slowProfiles_analyticAt (S : SlowProfileList)
    (t : ℝ × ℝ × ℝ × Space S.count) (j : Fin S.count)
    (hq : 0 < t.1) (hQ : 0 < t.2.1) (hw : 0 < t.2.2.1) :
    AnalyticAt ℝ (fun t => slowProfiles S t.1 t.2.1 t.2.2.1 t.2.2.2 j) t := by
  have h1 : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space S.count => t.1) t :=
    analyticAt_fst.comp analyticAt_id
  have h21 : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_id)
  have h221 : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id))
  have h222 : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.2) t :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id))
  have heq_chi : (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.2 j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S.count => ℝ) j) ∘
        (fun t => t.2.2.2) := by
    funext s
    simp [ContinuousLinearMap.proj_apply]
  have hchi : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.2 j) t := by
    rw [heq_chi]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S.count => ℝ) j).analyticAt
      _).comp h222
  by_cases he : S.exponent j < 0
  · -- Negative-exponent branch uses `w / q`.
    have hbase : AnalyticAt ℝ
        (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.1 / t.1) t :=
      h221.div h1 (ne_of_gt hq)
    have hpos : 0 < t.2.2.1 / t.1 := div_pos hw hq
    have hrpow : AnalyticAt ℝ
        (fun t : ℝ × ℝ × ℝ × Space S.count =>
          Real.rpow (t.2.2.1 / t.1) (S.exponent j : ℝ)) t :=
      analyticAt_rpow_comp (S.exponent j : ℝ) hbase hpos
    have hbranch : (fun t : ℝ × ℝ × ℝ × Space S.count =>
        slowProfiles S t.1 t.2.1 t.2.2.1 t.2.2.2 j) =
        fun t => t.2.2.2 j * Real.rpow (t.2.2.1 / t.1) (S.exponent j : ℝ) := by
      funext s
      unfold slowProfiles
      rw [if_pos he]
    rw [hbranch]
    exact hchi.mul hrpow
  · -- Nonnegative-exponent branch uses `w / Q`.
    have hbase : AnalyticAt ℝ
        (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.1 / t.2.1) t :=
      h221.div h21 (ne_of_gt hQ)
    have hpos : 0 < t.2.2.1 / t.2.1 := div_pos hw hQ
    have hrpow : AnalyticAt ℝ
        (fun t : ℝ × ℝ × ℝ × Space S.count =>
          Real.rpow (t.2.2.1 / t.2.1) (S.exponent j : ℝ)) t :=
      analyticAt_rpow_comp (S.exponent j : ℝ) hbase hpos
    have hbranch : (fun t : ℝ × ℝ × ℝ × Space S.count =>
        slowProfiles S t.1 t.2.1 t.2.2.1 t.2.2.2 j) =
        fun t => t.2.2.2 j * Real.rpow (t.2.2.1 / t.2.1) (S.exponent j : ℝ) := by
      funext s
      unfold slowProfiles
      rw [if_neg he]
    rw [hbranch]
    exact hchi.mul hrpow

/-- Left-charge profiles are analytic at positive clocks. -/
theorem leftProfiles_analyticAt (E : ChargeList) (β : Fin E.count → ℚ)
    (t : ℝ × ℝ × ℝ × Space E.count) (j : Fin E.count)
    (hq : 0 < t.1) (hw : 0 < t.2.2.1) :
    AnalyticAt ℝ (fun t => additiveLeftProfiles E β t.1 t.2.1 t.2.2.1 t.2.2.2 j) t := by
  have hqproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count => t.1) t :=
    analyticAt_fst.comp analyticAt_id
  have hdproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_id)
  have hwproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id))
  have heproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.2) t :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id))
  have heq_amp : (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.2 j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin E.count => ℝ) j) ∘
        (fun t => t.2.2.2) := by
    funext s
    simp [ContinuousLinearMap.proj_apply]
  have hampf : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.2 j) t := by
    rw [heq_amp]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin E.count => ℝ) j).analyticAt
      _).comp heproj
  have hbase : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.1 / t.1) t :=
    hwproj.div hqproj (ne_of_gt hq)
  have hpos : 0 < t.2.2.1 / t.1 := div_pos hw hq
  have hrpow : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × Space E.count =>
        Real.rpow (t.2.2.1 / t.1) (β j : ℝ)) t :=
    analyticAt_rpow_comp (β j : ℝ) hbase hpos
  have hact : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × Space E.count =>
        t.2.2.1 + t.2.1 * t.1 * Real.log (t.2.2.1 / t.1)) t :=
    hwproj.add ((hdproj.mul hqproj).mul
      (AnalyticAt.comp (g := Real.log)
        (f := fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.1 / t.1) (x := t)
        (analyticAt_log hpos) hbase))
  have hexp : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count =>
      Real.exp (-((E.weight j : ℝ)) *
        (t.2.2.1 + t.2.1 * t.1 * Real.log (t.2.2.1 / t.1) - t.1))) t :=
    AnalyticAt.rexp (analyticAt_const.mul (hact.sub hqproj))
  have hbranch : (fun t : ℝ × ℝ × ℝ × Space E.count =>
      additiveLeftProfiles E β t.1 t.2.1 t.2.2.1 t.2.2.2 j) =
      fun t => t.2.2.2 j * Real.rpow (t.2.2.1 / t.1) (β j : ℝ) *
        Real.exp (-((E.weight j : ℝ)) *
          (t.2.2.1 + t.2.1 * t.1 * Real.log (t.2.2.1 / t.1) - t.1)) := by
    funext s
    unfold additiveLeftProfiles action
    ring_nf
  rw [hbranch]
  exact (hampf.mul hrpow).mul hexp

/-- Right-charge profiles are analytic at positive clocks. -/
theorem rightProfiles_analyticAt (H : ChargeList) (ν : Fin H.count → ℚ)
    (t : ℝ × ℝ × ℝ × ℝ × Space H.count) (j : Fin H.count)
    (hq : 0 < t.1) (hQ : 0 < t.2.1) (hw : 0 < t.2.2.2.1) :
    AnalyticAt ℝ (fun t => additiveRightProfiles H ν t.1 t.2.1 t.2.2.1 t.2.2.2.1
      t.2.2.2.2 j) t := by
  have hqproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.1) t :=
    analyticAt_fst.comp analyticAt_id
  have hQproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_id)
  have hdproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id))
  have hwproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.1) t :=
    analyticAt_fst.comp
      (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id)))
  have heproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.2) t :=
    analyticAt_snd.comp
      (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id)))
  have heq_amp : (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.2 j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H.count => ℝ) j) ∘
        (fun t => t.2.2.2.2) := by
    funext s
    simp [ContinuousLinearMap.proj_apply]
  have hampf : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.2 j) t := by
    rw [heq_amp]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H.count => ℝ) j).analyticAt
      _).comp heproj
  have hbase : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.1 / t.2.1) t :=
    hwproj.div hQproj (ne_of_gt hQ)
  have hpos : 0 < t.2.2.2.1 / t.2.1 := div_pos hw hQ
  have hrpow : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count =>
        Real.rpow (t.2.2.2.1 / t.2.1) (ν j : ℝ)) t :=
    analyticAt_rpow_comp (ν j : ℝ) hbase hpos
  have hqbase : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.1 / t.1) t :=
    hwproj.div hqproj (ne_of_gt hq)
  have hqpos : 0 < t.2.2.2.1 / t.1 := div_pos hw hq
  have hact : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count =>
        t.2.2.2.1 + t.2.2.1 * t.1 * Real.log (t.2.2.2.1 / t.1)) t :=
    hwproj.add ((hdproj.mul hqproj).mul
      (AnalyticAt.comp (g := Real.log)
        (f := fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.1 / t.1) (x := t)
        (analyticAt_log hqpos) hqbase))
  have hexp : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count =>
      Real.exp (-((H.weight j : ℝ)) *
        (t.2.1 - (t.2.2.2.1 + t.2.2.1 * t.1 * Real.log (t.2.2.2.1 / t.1))))) t :=
    AnalyticAt.rexp (analyticAt_const.mul (hQproj.sub hact))
  have hbranch : (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count =>
      additiveRightProfiles H ν t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 j) =
      fun t => t.2.2.2.2 j * Real.rpow (t.2.2.2.1 / t.2.1) (ν j : ℝ) *
        Real.exp (-((H.weight j : ℝ)) *
          (t.2.1 - (t.2.2.2.1 + t.2.2.1 * t.1 * Real.log (t.2.2.2.1 / t.1)))) := by
    funext s
    unfold additiveRightProfiles action
    ring_nf
  rw [hbranch]
  exact (hampf.mul hrpow).mul hexp

/-- Action deviation from box data: splits the letter guard hypothesis
into a weight gap plus a log factor. -/
theorem action_deviation_le (q δ w D E L : ℝ) (hq : 0 < q)
    (hδ : |δ| ≤ D) (hwq : |w - q| ≤ E) (hlog : |Real.log (w / q)| ≤ L) :
    |action q δ w - q| ≤ E + D * q * L := by
  have hqq : |q| = q := abs_of_pos hq
  have e0 : action q δ w - q = (w - q) + δ * q * Real.log (w / q) := by
    unfold action
    ring
  have e2 : |q| * |Real.log (w / q)| ≤ q * L :=
    mul_le_mul (le_of_eq hqq) hlog (abs_nonneg _) hq.le
  have e3 : |δ * q * Real.log (w / q)| ≤ D * q * L := by
    have ef : |δ * q * Real.log (w / q)| = |δ| * (|q| * |Real.log (w / q)|) := by
      rw [abs_mul, abs_mul, mul_assoc]
    have hc0 : 0 ≤ |q| * |Real.log (w / q)| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hD0 : 0 ≤ D := le_trans (abs_nonneg _) hδ
    rw [ef]
    calc |δ| * (|q| * |Real.log (w / q)|)
        ≤ D * (q * L) := mul_le_mul hδ e2 hc0 hD0
      _ = D * q * L := by ring
  calc |action q δ w - q| = |(w - q) + δ * q * Real.log (w / q)| := by rw [e0]
    _ ≤ |w - q| + |δ * q * Real.log (w / q)| := abs_add_le _ _
    _ ≤ E + D * q * L := by linarith [hwq, e3]

end Hilbert16.PowerAnnuli

#print axioms Hilbert16.PowerAnnuli.slowProfiles_coord_le
#print axioms Hilbert16.PowerAnnuli.slowProfiles_bounded
#print axioms Hilbert16.PowerAnnuli.leftProfiles_coord_le
#print axioms Hilbert16.PowerAnnuli.rightProfiles_coord_le
#print axioms Hilbert16.PowerAnnuli.leftProfiles_bounded
#print axioms Hilbert16.PowerAnnuli.rightProfiles_bounded
#print axioms Hilbert16.PowerAnnuli.analyticAt_rpow_comp
#print axioms Hilbert16.PowerAnnuli.action_deviation_le
#print axioms Hilbert16.PowerAnnuli.slowProfiles_analyticAt
#print axioms Hilbert16.PowerAnnuli.leftProfiles_analyticAt
#print axioms Hilbert16.PowerAnnuli.rightProfiles_analyticAt
