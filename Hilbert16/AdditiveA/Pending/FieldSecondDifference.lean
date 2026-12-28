import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.SlopeLipschitz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.PrimitiveModels
/-! # Second differences of the field in the state -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Write `g = additiveAFieldValue L.geometry S upper q R x`,
`s = additiveAStateSlope … x` (its derivative; `g` is analytic on `‖v‖ < S.stateRadius`) and
`N (V, Φ) = ∫₀¹ s (V + t Φ) dt`, so `g (V + Φ) - g V = N (V, Φ) Φ` (FTC along the segment,
all points in the quarter state disk). Then the expression equals
`(N (V, Φ) - s V) (Φ - Φ̂) + (N (V, Φ) - N (V̂, Φ̂)) Φ̂`. By `neighbor_slope_lipschitz` (constant
`Ls = 16 bound / stateRadius ^ 2` on the quarter disk), `‖N (V, Φ) - s V‖ ≤ Ls ‖Φ‖` and
`‖N (V, Φ) - N (V̂, Φ̂)‖ ≤ Ls (‖V - V̂‖ + ‖Φ - Φ̂‖)`. -/
private lemma additiveAFieldValue_hasDerivAt {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {v : ℂ} (hv : ‖v‖ < S.stateRadius) :
    HasDerivAt (additiveAFieldValue L.geometry S upper q R x)
      (additiveAStateSlope L.geometry S upper q R x v) v := by
  have hargs : AnalyticAt ℂ
      (fun u : ℂ => additiveAArguments L.geometry S upper q R x u) v := by
    apply analyticAt_pi_iff.mpr
    intro j
    change AnalyticAt ℂ (fun u : ℂ =>
      (Fin.append (Fin.append
        (fun i => lateralSlowProfiles L.geometry S.slow upper q R x (Fin.castAdd 1 i))
        (fun _ : Fin 1 => u))
        (fun i => x.2.2 (Fin.natAdd (S.slow.count + 1) i))) j) v
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        exact analyticAt_const
      · simp only [Fin.append_left, Fin.append_right]
        exact analyticAt_id
    · simp only [Fin.append_right]
      exact analyticAt_const
  have hpoint : additiveAArguments L.geometry S upper q R x v ∈ S.field.domain :=
    L.field_room upper q R x v hq hR hx hv
  have han : AnalyticAt ℂ (additiveAFieldValue L.geometry S upper q R x) v :=
    AnalyticAt.comp (S.field.analytic _ hpoint) hargs
  exact han.differentiableAt.hasDerivAt

private lemma norm_sub_le_of_segment {H H' : ℂ → ℂ} {A B : ℂ} {M : ℝ}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt H (H' (A + (s : ℂ) * (B - A))) (A + (s : ℂ) * (B - A)))
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖H' (A + (s : ℂ) * (B - A))‖ ≤ M) :
    ‖H B - H A‖ ≤ M * ‖B - A‖ := by
  let φ : ℝ → ℂ := fun s => H (A + (s : ℂ) * (B - A))
  have hγ (s : ℝ) :
      HasDerivAt (fun t : ℝ => A + (t : ℂ) * (B - A)) (B - A) s := by
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
      change HasDerivAt (fun t : ℝ => Complex.ofRealCLM t) (Complex.ofRealCLM 1) s
      exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa using (hcast.mul_const (B - A)).const_add A
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (H' (A + (s : ℂ) * (B - A)) * (B - A)) s := by
    intro s hs
    exact (hH s hs).comp s (hγ s)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := φ) (f' := fun s => H' (A + (s : ℂ) * (B - A)) * (B - A))
    (C := M * ‖B - A‖)
    (fun s hs => (hφ s hs).hasDerivWithinAt)
    (fun s hs => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM s (Ico_subset_Icc_self hs)) (norm_nonneg _))
  simpa [φ] using hseg

private lemma segment_norm_le {A B : ℂ} {R : ℝ} (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖A + (t : ℂ) * (B - A)‖ ≤ R := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have hid : A + (t : ℂ) * (B - A) = ((1 - t : ℝ) : ℂ) * A + (t : ℂ) * B := by
    push_cast
    ring
  rw [hid]
  calc ‖((1 - t : ℝ) : ℂ) * A + (t : ℂ) * B‖
    _ ≤ ‖((1 - t : ℝ) : ℂ) * A‖ + ‖(t : ℂ) * B‖ := norm_add_le _ _
    _ = (1 - t) * ‖A‖ + t * ‖B‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * R + t * R := by
      gcongr
    _ = R := by ring

private lemma segment_norm_le_add {A B : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖A + (t : ℂ) * (B - A)‖ ≤ ‖A‖ + ‖B‖ := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have hid : A + (t : ℂ) * (B - A) = ((1 - t : ℝ) : ℂ) * A + (t : ℂ) * B := by
    push_cast
    ring
  rw [hid]
  calc ‖((1 - t : ℝ) : ℂ) * A + (t : ℂ) * B‖
    _ ≤ ‖((1 - t : ℝ) : ℂ) * A‖ + ‖(t : ℂ) * B‖ := norm_add_le _ _
    _ = (1 - t) * ‖A‖ + t * ‖B‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    _ ≤ 1 * ‖A‖ + 1 * ‖B‖ := by
      gcongr
      linarith
    _ = ‖A‖ + ‖B‖ := by ring

/-- Second differences of the field in the state on an eighth of the state
disk, with the Lipschitz constant `16 bound / stateRadius ^ 2` of the slope. -/
theorem field_second_difference {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {V V' Φ Φ' : ℂ} (hV : ‖V‖ ≤ S.stateRadius / 8) (hV' : ‖V'‖ ≤ S.stateRadius / 8)
    (hΦ : ‖Φ‖ ≤ S.stateRadius / 8) (hΦ' : ‖Φ'‖ ≤ S.stateRadius / 8) :
    ‖(additiveAFieldValue L.geometry S upper q R x (V + Φ) -
          additiveAFieldValue L.geometry S upper q R x V) -
        (additiveAFieldValue L.geometry S upper q R x (V' + Φ') -
          additiveAFieldValue L.geometry S upper q R x V') -
        additiveAStateSlope L.geometry S upper q R x V * (Φ - Φ')‖ ≤
      16 * S.field.bound / S.stateRadius ^ 2 *
        ((‖Φ‖ + ‖Φ'‖) * ‖Φ - Φ'‖ + ‖Φ'‖ * ‖V - V'‖) := by
  set g := additiveAFieldValue L.geometry S upper q R x
  set s := additiveAStateSlope L.geometry S upper q R x
  set Ls := 16 * S.field.bound / S.stateRadius ^ 2
  have hsr_pos : 0 < S.stateRadius := S.stateRadius_positive
  have hLs_nonneg : 0 ≤ Ls := by
    apply div_nonneg
    · exact mul_nonneg (by norm_num) S.field.bound_positive.le
    · exact sq_nonneg _
  let F : ℂ → ℂ := fun w => g (V + w) - s V * w
  let H : ℂ → ℂ := fun u => g (u + Φ') - g u
  have hdecomp : ((g (V + Φ) - g V) - (g (V' + Φ') - g V') - s V * (Φ - Φ')) =
      (F Φ - F Φ') + (H V - H V') := by
    dsimp [F, H]
    ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  have hT1 : ‖F Φ - F Φ'‖ ≤ (Ls * (‖Φ‖ + ‖Φ'‖)) * ‖Φ - Φ'‖ := by
    refine norm_sub_le_of_segment (H := F) (H' := fun w => s (V + w) - s V)
      (A := Φ') (B := Φ) (M := Ls * (‖Φ‖ + ‖Φ'‖)) ?_ ?_
    · intro t ht
      set w := Φ' + (t : ℂ) * (Φ - Φ')
      have hw : ‖w‖ ≤ S.stateRadius / 8 := segment_norm_le hΦ' hΦ ht
      have hVw : ‖V + w‖ ≤ S.stateRadius / 4 := by
        calc ‖V + w‖ ≤ ‖V‖ + ‖w‖ := norm_add_le _ _
          _ ≤ S.stateRadius / 8 + S.stateRadius / 8 := add_le_add hV hw
          _ = S.stateRadius / 4 := by ring
      have hVw_lt : ‖V + w‖ < S.stateRadius := by
        linarith [hVw, hsr_pos]
      have hg : HasDerivAt g (s (V + w)) (V + w) :=
        additiveAFieldValue_hasDerivAt L hq hR hx hVw_lt
      have hlin : HasDerivAt (fun u : ℂ => V + u) 1 w := (hasDerivAt_id' w).const_add V
      have hcomp : HasDerivAt (fun u : ℂ => g (V + u)) (s (V + w)) w := by
        convert hg.comp w hlin using 1
        · ext u; rfl
        · ring
      have hmul : HasDerivAt (fun u : ℂ => s V * u) (s V) w := by
        convert (hasDerivAt_id' w).const_mul (s V) using 1
        ring
      exact hcomp.sub hmul
    · intro t ht
      set w := Φ' + (t : ℂ) * (Φ - Φ')
      have hw : ‖w‖ ≤ S.stateRadius / 8 := segment_norm_le hΦ' hΦ ht
      have hVw : ‖V + w‖ ≤ S.stateRadius / 4 := by
        calc ‖V + w‖ ≤ ‖V‖ + ‖w‖ := norm_add_le _ _
          _ ≤ S.stateRadius / 8 + S.stateRadius / 8 := add_le_add hV hw
          _ = S.stateRadius / 4 := by ring
      have hV_le : ‖V‖ ≤ S.stateRadius / 4 := by linarith [hV, hsr_pos]
      have hdiff := neighbor_slope_lipschitz L hq hR hx (V + w) V hVw hV_le
      have hsub : ‖(V + w) - V‖ = ‖w‖ := by
        congr 1
        ring
      rw [hsub] at hdiff
      have hw_add : ‖w‖ ≤ ‖Φ‖ + ‖Φ'‖ := by
        have := segment_norm_le_add (A := Φ') (B := Φ) ht
        linarith
      calc ‖s (V + w) - s V‖ ≤ Ls * ‖w‖ := hdiff
        _ ≤ Ls * (‖Φ‖ + ‖Φ'‖) := mul_le_mul_of_nonneg_left hw_add hLs_nonneg
  have hT2 : ‖H V - H V'‖ ≤ (Ls * ‖Φ'‖) * ‖V - V'‖ := by
    refine norm_sub_le_of_segment (H := H) (H' := fun u => s (u + Φ') - s u)
      (A := V') (B := V) (M := Ls * ‖Φ'‖) ?_ ?_
    · intro t ht
      set u := V' + (t : ℂ) * (V - V')
      have hu : ‖u‖ ≤ S.stateRadius / 8 := segment_norm_le hV' hV ht
      have huΦ : ‖u + Φ'‖ ≤ S.stateRadius / 4 := by
        calc ‖u + Φ'‖ ≤ ‖u‖ + ‖Φ'‖ := norm_add_le _ _
          _ ≤ S.stateRadius / 8 + S.stateRadius / 8 := add_le_add hu hΦ'
          _ = S.stateRadius / 4 := by ring
      have huΦ_lt : ‖u + Φ'‖ < S.stateRadius := by
        linarith [huΦ, hsr_pos]
      have hu_lt : ‖u‖ < S.stateRadius := by
        linarith [hu, hsr_pos]
      have hg1 : HasDerivAt g (s (u + Φ')) (u + Φ') :=
        additiveAFieldValue_hasDerivAt L hq hR hx huΦ_lt
      have hlin1 : HasDerivAt (fun w : ℂ => w + Φ') 1 u := (hasDerivAt_id' u).add_const Φ'
      have hcomp1 : HasDerivAt (fun w : ℂ => g (w + Φ')) (s (u + Φ')) u := by
        convert hg1.comp u hlin1 using 1
        · ext w; rfl
        · ring
      have hg2 : HasDerivAt g (s u) u :=
        additiveAFieldValue_hasDerivAt L hq hR hx hu_lt
      exact hcomp1.sub hg2
    · intro t ht
      set u := V' + (t : ℂ) * (V - V')
      have hu : ‖u‖ ≤ S.stateRadius / 8 := segment_norm_le hV' hV ht
      have huΦ : ‖u + Φ'‖ ≤ S.stateRadius / 4 := by
        calc ‖u + Φ'‖ ≤ ‖u‖ + ‖Φ'‖ := norm_add_le _ _
          _ ≤ S.stateRadius / 8 + S.stateRadius / 8 := add_le_add hu hΦ'
          _ = S.stateRadius / 4 := by ring
      have hu_le : ‖u‖ ≤ S.stateRadius / 4 := by linarith [hu, hsr_pos]
      have hdiff := neighbor_slope_lipschitz L hq hR hx (u + Φ') u huΦ hu_le
      have hsub : ‖(u + Φ') - u‖ = ‖Φ'‖ := by
        congr 1
        ring
      rw [hsub] at hdiff
      exact hdiff
  have htotal := add_le_add hT1 hT2
  calc ‖F Φ - F Φ'‖ + ‖H V - H V'‖
    _ ≤ (Ls * (‖Φ‖ + ‖Φ'‖)) * ‖Φ - Φ'‖ + (Ls * ‖Φ'‖) * ‖V - V'‖ := htotal
    _ = Ls * ((‖Φ‖ + ‖Φ'‖) * ‖Φ - Φ'‖ + ‖Φ'‖ * ‖V - V'‖) := by ring

end Hilbert16.AdditiveA
