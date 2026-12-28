import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Writing
/-!
# Pulling back prepared writings

Let a function have a prepared writing on a set `E`, and let a substitution
of the last coordinate map `D` into `E`. If on `D` the distance of the
substituted point to the old center factors as a positive coefficient, a
power of the distance to a new center, and a positive analytic unit of new
bounded monomial arguments, then the substituted function has a prepared
writing on `D` with the new center. Its arguments are the new arguments
followed by the old arguments divided by the matching powers of the unit.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

/-- Positive real powers of a positive analytic function are analytic. -/
theorem analyticAt_rpow_of_pos {m : ℕ} {f : Space m → ℝ} {v : Space m}
    (hf : AnalyticAt ℝ f v) (hpos : 0 < f v) (r : ℝ) :
    AnalyticAt ℝ (fun w => f w ^ r) v := by
  have h1 : AnalyticAt ℝ (fun w => Real.log (f w)) v := (analyticAt_log hpos).comp hf
  have h := (h1.mul (analyticAt_const (v := r))).rexp'
  refine h.congr ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hpos)] with w hw
  rw [Real.rpow_def_of_pos hw]
  rfl

/-- A set of points with uniformly bounded coordinates is bounded. -/
theorem isBounded_of_coord {m : ℕ} {S : Set (Space m)} (K : ℝ)
    (h : ∀ v ∈ S, ∀ j, |v j| ≤ K) : Bornology.IsBounded S := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Space m)]
  refine ⟨max K 0, fun v hv => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr (fun j => ?_)
  rw [Real.norm_eq_abs]
  exact le_trans (h v hv j) (le_max_left _ _)

/-- Coordinates of a bounded set are uniformly bounded. -/
theorem coord_bound {m : ℕ} {S : Set (Space m)} (hS : Bornology.IsBounded S) :
    ∃ K : ℝ, ∀ v ∈ S, ∀ j, |v j| ≤ K := by
  obtain ⟨K, hK⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space m)).mp hS
  refine ⟨K, fun v hv j => ?_⟩
  have hv' := hK hv
  rw [Metric.mem_closedBall, dist_zero_right] at hv'
  have := norm_le_pi_norm v j
  rw [Real.norm_eq_abs] at this
  linarith

/-- The first block of coordinates. -/
def lb {a b : ℕ} (v : Space (a + b)) : Space a := fun i => v (Fin.castAdd b i)

/-- The last block of coordinates. -/
def rb {a b : ℕ} (v : Space (a + b)) : Space b := fun j => v (Fin.natAdd a j)

/-- The first block as a continuous linear map. -/
def lbCLM (a b : ℕ) : Space (a + b) →L[ℝ] Space a :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.castAdd b i))

/-- The last block as a continuous linear map. -/
def rbCLM (a b : ℕ) : Space (a + b) →L[ℝ] Space b :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (Fin.natAdd a j))

theorem lbCLM_apply {a b : ℕ} (v : Space (a + b)) : lbCLM a b v = lb v := rfl
theorem rbCLM_apply {a b : ℕ} (v : Space (a + b)) : rbCLM a b v = rb v := rfl

@[simp] theorem lb_append {a b : ℕ} (u : Space a) (w : Space b) : lb (Fin.append u w) = u := by
  funext i
  simp [lb]

@[simp] theorem rb_append {a b : ℕ} (u : Space a) (w : Space b) : rb (Fin.append u w) = w := by
  funext j
  simp [rb]

theorem monoArgs_append {n a b : ℕ} (θ : Space n → ℝ) (c : Fin a → Space n → ℝ)
    (c' : Fin b → Space n → ℝ) (q : Fin a → ℚ) (q' : Fin b → ℚ) (z : Space (n + 1)) :
    monoArgs θ (Fin.append c c') (Fin.append q q') z =
      Fin.append (monoArgs θ c q z) (monoArgs θ c' q' z) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [monoArgs]
  · simp [monoArgs]

theorem dist₁_nonneg {n : ℕ} (θ : Space n → ℝ) (z : Space (n + 1)) : 0 ≤ dist₁ θ z :=
  abs_nonneg _

/-- The pullback of a prepared writing along a factorized substitution. -/
noncomputable def Writing.pullback {n : ℕ} {P : (Space n → ℝ) → Prop} (hP : ReducedAlgebra P)
    {E D : Set (Space (n + 1))} {h : Space (n + 1) → ℝ} (W : Writing P E h)
    (σ : Space (n + 1) → Space (n + 1)) (hσi : ∀ z, Fin.init (σ z) = Fin.init z)
    (hσD : ∀ z ∈ D, σ z ∈ E) {θ' : Space n → ℝ} (hθ' : P θ')
    (F : DistFactor P D (fun z => dist₁ W.θ (σ z)) θ')
    (hcen : (∀ z ∈ D, z (Fin.last n) ≠ θ' (Fin.init z)) ∨
      (W.r * F.s = 0 ∧ (∀ j, F.q j = 0) ∧ ∀ j, W.q j * F.s = 0)) :
    Writing P D (fun z => h (σ z)) :=
  let Φ : Space (F.M + W.M) → Space W.M :=
    fun v j => rb v j * F.E (lb v) ^ (W.q j : ℝ)
  have hlbA : ∀ v, AnalyticAt ℝ (lb : Space (F.M + W.M) → Space F.M) v :=
    fun v => (lbCLM F.M W.M).analyticAt v
  have hrbA : ∀ v j, AnalyticAt ℝ (fun v : Space (F.M + W.M) => rb v j) v :=
    fun v j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (F.M + W.M) => ℝ)
      (Fin.natAdd F.M j)).analyticAt v
  have hEl : ∀ v, lb v ∈ F.O → AnalyticAt ℝ (fun v : Space (F.M + W.M) => F.E (lb v)) v :=
    fun v hv => (F.hE _ hv).comp (hlbA v)
  have hΦA : ∀ v, lb v ∈ F.O → AnalyticAt ℝ Φ v := by
    intro v hv
    refine AnalyticAt.pi (fun j => (hrbA v j).mul ?_)
    exact analyticAt_rpow_of_pos (hEl v hv) (F.hEpos _ hv) _
  have hΦC : ContinuousOn Φ (lb ⁻¹' F.O) := fun v hv => (hΦA v hv).continuousAt.continuousWithinAt
  have hlbC : Continuous (lb : Space (F.M + W.M) → Space F.M) := (lbCLM F.M W.M).continuous
  have hargs : ∀ z ∈ D, Φ (monoArgs θ' (Fin.append F.c (fun j x => W.c j x * F.lam x ^ (W.q j : ℝ)))
      (Fin.append F.q (fun j => W.q j * F.s)) z) = monoArgs W.θ W.c W.q (σ z) := by
    intro z hz
    funext j
    rw [monoArgs_append]
    simp only [Φ, lb_append, rb_append, monoArgs]
    rw [F.heq z hz, hσi]
    have hl := (F.hlampos (Fin.init z)).le
    have hd := dist₁_nonneg θ' z
    have he := (F.hEpos _ (F.hclosure (subset_closure (mem_image_of_mem _ hz)))).le
    rw [Real.mul_rpow (mul_nonneg hl (Real.rpow_nonneg hd _)) he,
      Real.mul_rpow hl (Real.rpow_nonneg hd _), ← Real.rpow_mul hd, Rat.cast_mul]
    ring_nf
  { θ := θ'
    A := fun x => W.A x * F.lam x ^ (W.r : ℝ)
    r := W.r * F.s
    M := F.M + W.M
    c := Fin.append F.c (fun j x => W.c j x * F.lam x ^ (W.q j : ℝ))
    q := Fin.append F.q (fun j => W.q j * F.s)
    V := fun v => F.E (lb v) ^ (W.r : ℝ) * W.V (Φ v)
    O := lb ⁻¹' F.O ∩ Φ ⁻¹' W.O
    hθ := hθ'
    hA := hP.mul _ _ W.hA (hP.rpow _ F.hlam F.hlampos W.r)
    hc := fun j => Fin.addCases (fun i => by simpa using F.hc i)
      (fun i => by simpa using hP.mul _ _ (W.hc i) (hP.rpow _ F.hlam F.hlampos (W.q i))) j
    hO := hΦC.isOpen_inter_preimage (F.hO.preimage hlbC) W.hO
    hV := fun v hv => (analyticAt_rpow_of_pos (hEl v hv.1) (F.hEpos _ hv.1) _).mul
      ((W.hV _ hv.2).comp (hΦA v hv.1))
    hVpos := fun v hv => mul_pos (Real.rpow_pos_of_pos (F.hEpos _ hv.1) _) (W.hVpos _ hv.2)
    hbdd := by
      obtain ⟨K₁, hK₁⟩ := coord_bound F.hbdd
      obtain ⟨K₂, hK₂⟩ := coord_bound W.hbdd
      have hcpt : IsCompact (closure (monoArgs θ' F.c F.q '' D)) :=
        Metric.isCompact_of_isClosed_isBounded isClosed_closure F.hbdd.closure
      have hbound (j : Fin W.M) : ∃ K, ∀ w ∈ closure (monoArgs θ' F.c F.q '' D),
          ‖F.E w ^ (-(W.q j : ℝ))‖ ≤ K := by
        refine hcpt.exists_bound_of_continuousOn (fun w hw => ?_)
        exact (analyticAt_rpow_of_pos (F.hE _ (F.hclosure hw)) (F.hEpos _ (F.hclosure hw))
          _).continuousAt.continuousWithinAt
      choose K₃ hK₃ using hbound
      refine isBounded_of_coord (max K₁ (K₂ * ∑ j, |K₃ j|)) ?_
      rintro _ ⟨z, hz, rfl⟩ j
      rw [monoArgs_append]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left]
        exact le_trans (hK₁ _ (mem_image_of_mem _ hz) i) (le_max_left _ _)
      · simp only [Fin.append_right]
        have hw : monoArgs θ' F.c F.q z ∈ closure (monoArgs θ' F.c F.q '' D) :=
          subset_closure (mem_image_of_mem _ hz)
        have hepos := F.hEpos _ (F.hclosure hw)
        have hid : monoArgs θ' (fun j x => W.c j x * F.lam x ^ (W.q j : ℝ))
            (fun j => W.q j * F.s) z i =
            monoArgs W.θ W.c W.q (σ z) i * F.E (monoArgs θ' F.c F.q z) ^ (-(W.q i : ℝ)) := by
          have := congrFun (hargs z hz) i
          rw [monoArgs_append] at this
          simp only [Φ, lb_append, rb_append] at this
          rw [← this, mul_assoc, ← Real.rpow_add hepos, add_neg_cancel, Real.rpow_zero, mul_one]
        rw [hid, abs_mul]
        have h1 := hK₂ _ (mem_image_of_mem _ (hσD z hz)) i
        have h2 : |F.E (monoArgs θ' F.c F.q z) ^ (-(W.q i : ℝ))| ≤ ∑ j, |K₃ j| := by
          have := hK₃ i _ hw
          rw [Real.norm_eq_abs] at this
          exact le_trans this (le_trans (le_abs_self _)
            (Finset.single_le_sum (f := fun j => |K₃ j|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ i)))
        have hK₂nn : 0 ≤ K₂ := le_trans (abs_nonneg _) h1
        calc |monoArgs W.θ W.c W.q (σ z) i| * |F.E (monoArgs θ' F.c F.q z) ^ (-(W.q i : ℝ))|
            ≤ K₂ * ∑ j, |K₃ j| := mul_le_mul h1 h2 (abs_nonneg _) hK₂nn
          _ ≤ max K₁ (K₂ * ∑ j, |K₃ j|) := le_max_right _ _
    hclosure := by
      intro v hv
      have hlbv : lb v ∈ closure (monoArgs θ' F.c F.q '' D) := by
        refine map_mem_closure hlbC hv ?_
        rintro _ ⟨z, hz, rfl⟩
        rw [monoArgs_append, lb_append]
        exact mem_image_of_mem _ hz
      refine ⟨F.hclosure hlbv, ?_⟩
      apply W.hclosure
      have hcont : ContinuousAt Φ v := (hΦA v (F.hclosure hlbv)).continuousAt
      have hmem := hcont.continuousWithinAt.mem_closure_image hv
      refine closure_mono ?_ hmem
      rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      rw [hargs z hz]
      exact mem_image_of_mem _ (hσD z hz)
    hcenter := by
      rcases hcen with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h1, fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j⟩
        · simpa using h2 i
        · simpa using h3 i
    heq := by
      intro z hz
      have hσ := W.heq (σ z) (hσD z hz)
      rw [hσ, hσi, ← hargs z hz, F.heq z hz]
      have hl := (F.hlampos (Fin.init z)).le
      have hd := dist₁_nonneg θ' z
      have he := (F.hEpos _ (F.hclosure (subset_closure (mem_image_of_mem _ hz)))).le
      generalize W.V (Φ _) = t
      rw [monoArgs_append, lb_append]
      rw [Real.mul_rpow (mul_nonneg hl (Real.rpow_nonneg hd _)) he,
        Real.mul_rpow hl (Real.rpow_nonneg hd _), ← Real.rpow_mul hd, Rat.cast_mul,
        mul_comm (F.s : ℝ) (W.r : ℝ)]
      ring }

end Hilbert16.SetCells.Reduced
