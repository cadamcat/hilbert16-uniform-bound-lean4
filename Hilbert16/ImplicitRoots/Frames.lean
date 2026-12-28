import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
/-!
# Directional jets and coordinate frames

Iterated directional derivatives agree with the iterated Fréchet derivative
applied to the directions, on any open set where the function is smooth
enough. A finite coordinate frame bounds a multilinear map by its values on
frame vectors, and a marked frame coordinate propagates numerical smallness.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter
open scoped Topology

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Iterated directional derivatives; the head of the list is differentiated last. -/
def dirJet (ds : List W) (f : W → Y) : W → Y :=
  match ds with
  | [] => f
  | d :: rest => fun x => fderiv ℝ (dirJet rest f) x d

theorem dirJet_eq_iteratedFDeriv {f : W → Y} {O : Set W} (hO : IsOpen O) {n : ℕ}
    (hf : ContDiffOn ℝ n f O) :
    ∀ (ds : List W), ds.length ≤ n → ∀ x ∈ O,
      dirJet ds f x = iteratedFDeriv ℝ ds.length f x (fun k => ds.get k)
  | [], _, x, _ => by simp [dirJet]
  | d :: rest, hlen, x, hx => by
    have hlen' : rest.length < n := by simp at hlen; omega
    have hev : dirJet rest f =ᶠ[𝓝 x]
        fun z => iteratedFDeriv ℝ rest.length f z (fun k => rest.get k) := by
      filter_upwards [hO.mem_nhds hx] with z hz
      exact dirJet_eq_iteratedFDeriv hO hf rest hlen'.le z hz
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ rest.length f) x :=
      (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast hlen')
    have happ : HasFDerivAt (fun z => iteratedFDeriv ℝ rest.length f z (fun k => rest.get k))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin rest.length => W) Y
          (fun k => rest.get k)).comp (fderiv ℝ (iteratedFDeriv ℝ rest.length f) x)) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin rest.length => W) Y
        (fun k => rest.get k)).hasFDerivAt.comp x hdiff.hasFDerivAt
    show fderiv ℝ (dirJet rest f) x d = _
    rw [hev.fderiv_eq, happ.fderiv]
    rfl

/-- Directional jets along a word of frame directions. -/
theorem dirJet_ofFn {f : W → Y} {O : Set W} (hO : IsOpen O) {n : ℕ} (hf : ContDiffOn ℝ n f O)
    {ι : Type*} (dir : ι → W) {j : ℕ} (t : Fin j → ι) (hj : j ≤ n) {x : W} (hx : x ∈ O) :
    dirJet ((List.ofFn t).map dir) f x = iteratedFDeriv ℝ j f x (fun k => dir (t k)) := by
  rw [dirJet_eq_iteratedFDeriv hO hf _ (by simpa using hj) x hx]
  have key : ∀ (l : List W) (hl : l.length = j),
      (∀ k : Fin j, l.get (Fin.cast hl.symm k) = dir (t k)) →
      iteratedFDeriv ℝ l.length f x (fun k => l.get k) =
        iteratedFDeriv ℝ j f x (fun k => dir (t k)) := by
    intro l hl hget
    subst hl
    congr 1
    funext k
    exact hget k
  exact key _ (by simp) (fun k => by simp)

/-- A finite real coordinate frame. -/
structure CoordFrame (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (ι : Type*)
    [Fintype ι] where
  vec : ι → W
  coord : ι → W →L[ℝ] ℝ
  decompose : ∀ w, w = ∑ i, coord i w • vec i
  coord_le : ∀ i w, |coord i w| ≤ ‖w‖

variable {ι : Type*} [Fintype ι]

theorem CoordFrame.norm_apply_le [DecidableEq ι] (Fr : CoordFrame W ι) {j : ℕ}
    (φ : ContinuousMultilinearMap ℝ (fun _ : Fin j => W) Y) (w : Fin j → W) :
    ‖φ w‖ ≤ ∑ t : Fin j → ι, (∏ k, |Fr.coord (t k) (w k)|) * ‖φ (fun k => Fr.vec (t k))‖ := by
  have hw : w = fun k => ∑ i, Fr.coord i (w k) • Fr.vec i := funext fun k => Fr.decompose (w k)
  conv_lhs => rw [hw, φ.map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [φ.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod]

/-- Bound by values on frame vectors. -/
theorem CoordFrame.norm_le [DecidableEq ι] (Fr : CoordFrame W ι) {j : ℕ}
    (φ : ContinuousMultilinearMap ℝ (fun _ : Fin j => W) Y) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t : Fin j → ι, ‖φ (fun k => Fr.vec (t k))‖ ≤ M) :
    ‖φ‖ ≤ (Fintype.card ι : ℝ) ^ j * M := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
  refine (Fr.norm_apply_le φ w).trans ?_
  calc ∑ t : Fin j → ι, (∏ k, |Fr.coord (t k) (w k)|) * ‖φ (fun k => Fr.vec (t k))‖
      ≤ ∑ _t : Fin j → ι, (∏ k, ‖w k‖) * M := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul ?_ (h t) (norm_nonneg _)
          (by positivity)
        exact Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => Fr.coord_le _ _
    _ = (Fintype.card ι : ℝ) ^ j * M * ∏ k, ‖w k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- A marked frame coordinate: if some argument has vanishing coordinates outside the marked
indices, and all frame values containing a marked index are small, the value is small. -/
theorem CoordFrame.norm_apply_le_marked [DecidableEq ι] (Fr : CoordFrame W ι) {j : ℕ}
    (φ : ContinuousMultilinearMap ℝ (fun _ : Fin j => W) Y) (S : Set ι) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t : Fin j → ι, (∃ k, t k ∈ S) → ‖φ (fun k => Fr.vec (t k))‖ ≤ ε)
    (w : Fin j → W) (k₀ : Fin j) (hk₀ : ∀ i ∉ S, Fr.coord i (w k₀) = 0) :
    ‖φ w‖ ≤ (Fintype.card ι : ℝ) ^ j * ε * ∏ k, ‖w k‖ := by
  refine (Fr.norm_apply_le φ w).trans ?_
  calc ∑ t : Fin j → ι, (∏ k, |Fr.coord (t k) (w k)|) * ‖φ (fun k => Fr.vec (t k))‖
      ≤ ∑ _t : Fin j → ι, (∏ k, ‖w k‖) * ε := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases ht : t k₀ ∈ S
        · refine mul_le_mul ?_ (h t ⟨k₀, ht⟩) (norm_nonneg _) (by positivity)
          exact Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => Fr.coord_le _ _
        · have : ∏ k, |Fr.coord (t k) (w k)| = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀ _ ht])
          rw [this, zero_mul]
          positivity
    _ = (Fintype.card ι : ℝ) ^ j * ε * ∏ k, ‖w k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Bound for a real linear map by its values on frame vectors. -/
theorem CoordFrame.norm_clm_le (Fr : CoordFrame W ι) (ℓ : W →L[ℝ] Y) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖ℓ (Fr.vec i)‖ ≤ B) (w : W) :
    ‖ℓ w‖ ≤ (Fintype.card ι : ℝ) * B * ‖w‖ := by
  conv_lhs => rw [Fr.decompose w, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖ℓ (Fr.coord i w • Fr.vec i)‖ ≤ ∑ _i : ι, ‖w‖ * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (Fr.coord_le i w) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * B * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The standard frame of `Fin n → ℝ`. -/
def realFrame (n : ℕ) : CoordFrame (Fin n → ℝ) (Fin n) where
  vec j := Pi.single j 1
  coord j := ContinuousLinearMap.proj j
  decompose w := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  coord_le j w := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm w j

/-- The real frame of `Fin n → ℂ`: real and imaginary unit directions. -/
def complexFrame (n : ℕ) : CoordFrame (Fin n → ℂ) (Fin n × Bool) where
  vec s := Pi.single s.1 (if s.2 then Complex.I else 1)
  coord s := if s.2 then Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) s.1)
    else Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) s.1)
  decompose w := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      if_true, Bool.false_eq_true, if_false]
    rw [Finset.sum_eq_single i]
    · apply Complex.ext <;> simp
    · intro b _ hb
      simp [Pi.single_apply, Ne.symm hb]
    · simp
  coord_le s w := by
    rcases s with ⟨j, _ | _⟩
    · simp only [Bool.false_eq_true, if_false, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, ContinuousLinearMap.proj_apply]
      exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm w j)
    · simp only [if_true, ContinuousLinearMap.comp_apply,
        Complex.imCLM_apply, ContinuousLinearMap.proj_apply]
      exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm w j)

end Hilbert16.ImplicitRoots
