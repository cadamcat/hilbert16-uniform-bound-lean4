import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
/-!
# One class step respects the class equivalence
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec}

/-! ### Sums of a list of terms -/

private lemma sum_map_mul_left {α : Type*} (c : ℂ) (L : List α) (f : α → ℂ) :
    (L.map fun s => c * f s).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-! ### The class sum of a flattened list -/

private lemma clockClassSum_flatMap (L : ClockClassList S)
    (step : (MixedCoefficientPoint S → ℂ) × (ℤ × ℤ) → ClockClassList S)
    (κ : ℤ × ℤ) (pt : MixedCoefficientPoint S) :
    clockClassSum (L.flatMap step) κ pt = (L.map fun s => clockClassSum (step s) κ pt).sum := by
  induction L with
  | nil => simp [clockClassSum]
  | cons a as ih =>
    have hL : clockClassSum ((a :: as).flatMap step) κ pt
        = clockClassSum (step a) κ pt + clockClassSum (as.flatMap step) κ pt := by
      simp [clockClassSum, List.flatMap_cons, List.map_append, List.sum_append]
    rw [hL, ih]
    simp [clockClassSum, List.map_cons, List.sum_cons]

/-! ### The class sum of the single derivative step -/

private lemma if_shift_left {E : Type*} (f : E → ℂ) (a b k1 k2 : ℤ) (c : ℂ) (pt : E) :
    (if (a - 1, b) = (k1, k2) then (a : ℂ) * c * f pt else 0)
      = (if (a, b) = (k1 + 1, k2) then ((k1 + 1 : ℤ) : ℂ) * c * f pt else 0) := by
  by_cases h : (a, b) = (k1 + 1, k2)
  · have hh : a = k1 + 1 ∧ b = k2 := by simpa using h
    obtain ⟨ha, hb⟩ := hh
    subst ha; subst hb
    simp
  · have h' : ¬ ((a - 1, b) = (k1, k2)) := by
      intro hc
      apply h
      simp only [Prod.mk.injEq] at hc ⊢
      omega
    simp [h, h']

private lemma if_shift_right {E : Type*} (f : E → ℂ) (a b k1 k2 : ℤ) (c : ℂ) (pt : E) :
    (if (a, b - 1) = (k1, k2) then (b : ℂ) * c * f pt else 0)
      = (if (a, b) = (k1, k2 + 1) then ((k2 + 1 : ℤ) : ℂ) * c * f pt else 0) := by
  by_cases h : (a, b) = (k1, k2 + 1)
  · have hh : a = k1 ∧ b = k2 + 1 := by simpa using h
    obtain ⟨ha, hb⟩ := hh
    subst ha; subst hb
    simp
  · have h' : ¬ ((a, b - 1) = (k1, k2)) := by
      intro hc
      apply h
      simp only [Prod.mk.injEq] at hc ⊢
      omega
    simp [h, h']

private lemma clockClassSum_clockClassStep (ρ : ℝ × ℝ)
    (d : (ℂ × ℂ) × MixedCoefficientPoint S)
    (s : (MixedCoefficientPoint S → ℂ) × (ℤ × ℤ)) (κ : ℤ × ℤ) (pt : MixedCoefficientPoint S) :
    clockClassSum (clockClassStep ρ d s) κ pt =
      (if s.2 = κ then fderiv ℂ s.1 pt d.2 else 0)
      + (if s.2 = κ then -(((ρ.1 : ℂ) * d.1.1 + (ρ.2 : ℂ) * d.1.2)) * s.1 pt else 0)
      + (if s.2 = (κ.1 + 1, κ.2) then ((κ.1 + 1 : ℤ) : ℂ) * d.1.1 * s.1 pt else 0)
      + (if s.2 = (κ.1, κ.2 + 1) then ((κ.2 + 1 : ℤ) : ℂ) * d.1.2 * s.1 pt else 0) := by
  obtain ⟨f, a, b⟩ := s
  obtain ⟨k1, k2⟩ := κ
  simp only [clockClassSum, clockClassStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [if_shift_left f a b k1 k2 d.1.1 pt, if_shift_right f a b k1 k2 d.1.2 pt]
  ring

/-! ### Differentiability of a class sum -/

private lemma differentiableAt_clockClassSum (L : ClockClassList S) (pt : MixedCoefficientPoint S)
    (hdiff : ∀ s ∈ L, DifferentiableAt ℂ s.1 pt) (κ : ℤ × ℤ) :
    DifferentiableAt ℂ (clockClassSum L κ) pt := by
  induction L with
  | nil =>
    have hzero : clockClassSum ([] : ClockClassList S) κ = fun _ => (0 : ℂ) := by
      funext y; simp [clockClassSum]
    rw [hzero]
    exact differentiableAt_const 0
  | cons a as ih =>
    have hsplit : clockClassSum (a :: as) κ
        = fun y => (if a.2 = κ then a.1 y else 0) + clockClassSum as κ y := by
      funext y; simp [clockClassSum, List.map_cons, List.sum_cons]
    rw [hsplit]
    have hsingle : DifferentiableAt ℂ (fun y => if a.2 = κ then a.1 y else 0) pt := by
      by_cases ha : a.2 = κ
      · simpa [ha] using hdiff a (by simp)
      · simp [ha]
    exact hsingle.add (ih fun s hs => hdiff s (by simp [hs]))

/-! ### The derivative of a class sum -/

private lemma fderiv_clockClassSum (L : ClockClassList S) (pt : MixedCoefficientPoint S)
    (hdiff : ∀ s ∈ L, DifferentiableAt ℂ s.1 pt) (κ : ℤ × ℤ) (w : MixedCoefficientPoint S) :
    fderiv ℂ (clockClassSum L κ) pt w
      = (L.map fun s => if s.2 = κ then fderiv ℂ s.1 pt w else 0).sum := by
  induction L with
  | nil =>
    have hzero : clockClassSum ([] : ClockClassList S) κ = fun _ => (0 : ℂ) := by
      funext y; simp [clockClassSum]
    rw [hzero]
    simp [fderiv_const_apply]
  | cons a as ih =>
    have hsplit : clockClassSum (a :: as) κ
        = fun y => (if a.2 = κ then a.1 y else 0) + clockClassSum as κ y := by
      funext y; simp [clockClassSum, List.map_cons, List.sum_cons]
    have hsingle : DifferentiableAt ℂ (fun y => if a.2 = κ then a.1 y else 0) pt := by
      by_cases ha : a.2 = κ
      · simpa [ha] using hdiff a (by simp)
      · simp [ha]
    have hrest : DifferentiableAt ℂ (clockClassSum as κ) pt :=
      differentiableAt_clockClassSum as pt (fun s hs => hdiff s (by simp [hs])) κ
    rw [hsplit, fderiv_fun_add hsingle hrest]
    simp only [add_apply]
    have hsingle' : fderiv ℂ (fun y => if a.2 = κ then a.1 y else 0) pt w
        = if a.2 = κ then fderiv ℂ a.1 pt w else 0 := by
      by_cases ha : a.2 = κ
      · simp [ha]
      · simp [ha, fderiv_const_apply]
    rw [hsingle', ih (fun s hs => hdiff s (by simp [hs]))]
    simp [List.map_cons, List.sum_cons]

/-! ### Identifications of the class sums of the four pieces -/

private lemma sum_ite_mul_clockClassSum (L : ClockClassList S) (pt : MixedCoefficientPoint S)
    (κ : ℤ × ℤ) (c : ℂ) :
    (L.map fun s => if s.2 = κ then c * s.1 pt else 0).sum = c * clockClassSum L κ pt := by
  have hfun : (fun s : (MixedCoefficientPoint S → ℂ) × (ℤ × ℤ) =>
        if s.2 = κ then c * s.1 pt else 0)
      = (fun s : (MixedCoefficientPoint S → ℂ) × (ℤ × ℤ) =>
        c * (if s.2 = κ then s.1 pt else 0)) := by
    funext s; split_ifs <;> simp
  rw [hfun, sum_map_mul_left]
  simp [clockClassSum]

/-! ### The class sums after one derivative step, for a whole list -/

private lemma clockClassSum_flatMap_clockClassStep (ρ : ℝ × ℝ)
    (d : (ℂ × ℂ) × MixedCoefficientPoint S) (L : ClockClassList S)
    (pt : MixedCoefficientPoint S) (hdiff : ∀ s ∈ L, DifferentiableAt ℂ s.1 pt) (κ : ℤ × ℤ) :
    clockClassSum (L.flatMap (clockClassStep ρ d)) κ pt =
      fderiv ℂ (clockClassSum L κ) pt d.2
        - ((ρ.1 : ℂ) * d.1.1 + (ρ.2 : ℂ) * d.1.2) * clockClassSum L κ pt
        + ((κ.1 + 1 : ℤ) : ℂ) * d.1.1 * clockClassSum L (κ.1 + 1, κ.2) pt
        + ((κ.2 + 1 : ℤ) : ℂ) * d.1.2 * clockClassSum L (κ.1, κ.2 + 1) pt := by
  rw [clockClassSum_flatMap]
  have hmap : (L.map fun s => clockClassSum (clockClassStep ρ d s) κ pt)
      = (L.map fun s =>
          (if s.2 = κ then fderiv ℂ s.1 pt d.2 else 0)
          + (if s.2 = κ then -(((ρ.1 : ℂ) * d.1.1 + (ρ.2 : ℂ) * d.1.2)) * s.1 pt else 0)
          + (if s.2 = (κ.1 + 1, κ.2) then ((κ.1 + 1 : ℤ) : ℂ) * d.1.1 * s.1 pt else 0)
          + (if s.2 = (κ.1, κ.2 + 1) then ((κ.2 + 1 : ℤ) : ℂ) * d.1.2 * s.1 pt else 0)) := by
    apply List.map_congr_left
    intro s _
    exact clockClassSum_clockClassStep ρ d s κ pt
  rw [hmap]
  simp only [List.sum_map_add]
  rw [← fderiv_clockClassSum L pt hdiff κ d.2,
    sum_ite_mul_clockClassSum L pt κ (-(((ρ.1 : ℂ) * d.1.1 + (ρ.2 : ℂ) * d.1.2))),
    sum_ite_mul_clockClassSum L pt (κ.1 + 1, κ.2) (((κ.1 + 1 : ℤ) : ℂ) * d.1.1),
    sum_ite_mul_clockClassSum L pt (κ.1, κ.2 + 1) (((κ.2 + 1 : ℤ) : ℂ) * d.1.2)]
  ring

/-! ### Holomorphy of the single derivative step -/

private lemma clockClassStep_analytic (ρ : ℝ × ℝ) (d : (ℂ × ℂ) × MixedCoefficientPoint S)
    {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O)
    {s : (MixedCoefficientPoint S → ℂ) × (ℤ × ℤ)} (hs : AnalyticOnNhd ℂ s.1 O) :
    ClockClassAnalytic O (clockClassStep ρ d s) := by
  intro t ht
  simp only [clockClassStep, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · intro y hy
    have hd : AnalyticAt ℂ (fderiv ℂ s.1) y := hs.fderiv_of_isOpen hO y hy
    have hev : AnalyticAt ℂ (fun L : MixedCoefficientPoint S →L[ℂ] ℂ => L d.2)
        (fderiv ℂ s.1 y) := (ContinuousLinearMap.apply ℂ ℂ d.2).analyticAt _
    simpa [Function.comp_def] using hev.comp hd
  · simpa using (analyticOnNhd_const (v := -(((ρ.1 : ℂ) * d.1.1 + (ρ.2 : ℂ) * d.1.2)))).mul hs
  · simpa using (analyticOnNhd_const (v := (s.2.1 : ℂ) * d.1.1)).mul hs
  · simpa using (analyticOnNhd_const (v := (s.2.2 : ℂ) * d.1.2)).mul hs

private lemma clockClassAnalytic_flatMap_clockClassStep (ρ : ℝ × ℝ)
    (d : (ℂ × ℂ) × MixedCoefficientPoint S) {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O)
    (L : ClockClassList S) (hL : ClockClassAnalytic O L) :
    ClockClassAnalytic O (L.flatMap (clockClassStep ρ d)) := by
  intro t ht
  rw [List.mem_flatMap] at ht
  obtain ⟨s, hs, hts⟩ := ht
  exact clockClassStep_analytic ρ d hO (hL s hs) t hts

/-- One derivative step of class lists keeps holomorphy on an open set and respects the class equivalence.
Source: `08-mixed.tex:1130–1135,1366–1408`. -/
theorem clockClassStep_flatMap_equiv (ρ : ℝ × ℝ) (d : (ℂ × ℂ) × MixedCoefficientPoint S)
    {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O) {L₁ L₂ : ClockClassList S}
    (h₁ : ClockClassAnalytic O L₁) (h₂ : ClockClassAnalytic O L₂) (h : ClockClassEquiv O L₁ L₂) :
    ClockClassAnalytic O (L₁.flatMap (clockClassStep ρ d)) ∧
      ClockClassEquiv O (L₁.flatMap (clockClassStep ρ d)) (L₂.flatMap (clockClassStep ρ d)) := by
  refine ⟨clockClassAnalytic_flatMap_clockClassStep ρ d hO L₁ h₁, ?_⟩
  intro κ pt hpt
  have hd₁ : ∀ s ∈ L₁, DifferentiableAt ℂ s.1 pt :=
    fun s hs => (h₁ s hs pt hpt).differentiableAt
  have hd₂ : ∀ s ∈ L₂, DifferentiableAt ℂ s.1 pt :=
    fun s hs => (h₂ s hs pt hpt).differentiableAt
  rw [clockClassSum_flatMap_clockClassStep ρ d L₁ pt hd₁ κ,
    clockClassSum_flatMap_clockClassStep ρ d L₂ pt hd₂ κ]
  have hf : fderiv ℂ (clockClassSum L₁ κ) pt d.2
      = fderiv ℂ (clockClassSum L₂ κ) pt d.2 := by
    have he : clockClassSum L₁ κ =ᶠ[nhds pt] clockClassSum L₂ κ :=
      Filter.eventually_of_mem (hO.mem_nhds hpt) fun x hx => h κ x hx
    rw [Filter.EventuallyEq.fderiv_eq he]
  rw [hf, h κ pt hpt, h (κ.1 + 1, κ.2) pt hpt, h (κ.1, κ.2 + 1) pt hpt]

end Hilbert16.MixedLayers
