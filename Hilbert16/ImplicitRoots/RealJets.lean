import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.ImplicitBounds
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
/-!
# Finite derivative controls for the real implicit branch

The independent derivatives of the branch are bounded through the uniform
implicit-graph bounds. Along a slow source path the composed equation is an
implicit equation in time and unknowns; every time derivative of the field is
numerically small, so every positive time derivative of the root is small with
one constant fixed before the path family.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.EliminationNumerics

variable {p q : ℕ}

theorem realVectorIndependentJet_eq_dirJet {a : ℕ} (word : List (Fin a)) (f : Space a → Space q) :
    realVectorIndependentJet word f = dirJet (word.map fun j => (Pi.single j 1 : Space a)) f := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
    funext x
    simp only [realVectorIndependentJet, List.map_cons, dirJet, ih]

/-- Independent coordinate words compute iterated derivatives on frame vectors. -/
theorem realVectorIndependentJet_ofFn {a : ℕ} {f : Space a → Space q} {O : Set (Space a)}
    (hO : IsOpen O) {n : ℕ} (hf : ContDiffOn ℝ n f O) {j : ℕ} (t : Fin j → Fin a) (hj : j ≤ n)
    {x : Space a} (hx : x ∈ O) :
    realVectorIndependentJet (List.ofFn t) f x =
      iteratedFDeriv ℝ j f x (fun k => (realFrame a).vec (t k)) := by
  rw [realVectorIndependentJet_eq_dirJet]
  exact dirJet_ofFn hO hf _ t hj hx

theorem realImplicitPathEquation_append (P : RealRegularImplicitProblem p q) (path : ℝ → Space p)
    (u : ℝ) (x : Space q) :
    realImplicitPathEquation P path (Fin.append (fun _ : Fin 1 => u) x) =
      P.equation (Fin.append (path u) x) := by
  simp only [realImplicitPathEquation]
  congr 3
  funext j; simp

/-- The time inclusion `u ↦ (u, 0)`. -/
def timeIncl (q : ℕ) : ℝ →L[ℝ] Space (1 + q) :=
  (srcIncl 1 q).comp (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)

@[simp] theorem timeIncl_apply (u : ℝ) : timeIncl q u = Fin.append (fun _ : Fin 1 => u) 0 := rfl

theorem norm_timeIncl_le : ‖timeIncl q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [timeIncl_apply, one_mul]
  refine (norm_append_le _ _).trans (max_le ?_ (by simp))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => le_rfl

theorem point_eq_append (A : Space p) (x : Space q) :
    srcIncl p q A + unkIncl p q x = Fin.append A x := (append_eq_add A x).symm

theorem append_time_zero (u : ℝ) (x : Space q) : Fin.append (fun _ : Fin 1 => u) x 0 = u := by
  show Fin.append (fun _ : Fin 1 => u) x (Fin.castAdd q 0) = u
  simp

theorem append_time_tail (u : ℝ) (x : Space q) :
    (fun j => Fin.append (fun _ : Fin 1 => u) x (Fin.natAdd 1 j)) = x := by
  funext j; simp

/-- Derivative of an equation in its unknown block. -/
theorem fderiv_unknown_block {a b : ℕ} {F : Space (a + b) → Space q} {c : Space a} {x : Space b}
    (hd : DifferentiableAt ℝ F (Fin.append c x)) :
    fderiv ℝ (fun v => F (Fin.append c v)) x =
      (fderiv ℝ F (Fin.append c x)).comp (unkIncl a b) := by
  have hfun : (fun v => F (Fin.append c v)) = fun v => F (srcIncl a b c + unkIncl a b v) := by
    funext v; rw [point_eq_append]
  rw [hfun]
  have hin : HasFDerivAt (fun v => srcIncl a b c + unkIncl a b v) (unkIncl a b) x :=
    (unkIncl a b).hasFDerivAt.const_add _
  rw [← point_eq_append] at hd
  have h2 := (hd.hasFDerivAt.comp x hin).fderiv
  rw [point_eq_append] at h2
  exact h2

theorem realJet_component {w : ℝ → Space q} {u : ℝ} {a : ℕ} (hw : ContDiffAt ℝ a w u)
    (j : Fin q) :
    realJet a (fun v => ((w v j : ℝ) : ℂ)) u =
      ((iteratedFDeriv ℝ a w u (fun _ => 1) j : ℝ) : ℂ) := by
  set L : Space q →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  have hf : (fun v => ((w v j : ℝ) : ℂ)) = L ∘ w := rfl
  show (deriv^[a]) (fun v => ((w v j : ℝ) : ℂ)) u = _
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv, hf,
    L.iteratedFDeriv_comp_left hw le_rfl]
  simp [L]

section Branch

variable (P : RealRegularImplicitProblem p q) (Bv : RealOrdinaryBranch P)

theorem equation_contDiffOn (n : ℕ) : ContDiffOn ℝ n P.equation P.ambient :=
  P.analytic.contDiffOn P.ambient_open.uniqueDiffOn

theorem branch_mem_ball {y : Space p} (hy : y ∈ P.sourceDomain) :
    Bv.value y ∈ closedBall P.root P.radius :=
  closedBall_subset_closedBall (by linarith [P.radius_positive]) (Bv.inside y hy)

theorem branch_mem_ambient {y : Space p} (hy : y ∈ P.sourceDomain) :
    Fin.append y (Bv.value y) ∈ P.ambient :=
  P.full_room y hy _ (branch_mem_ball P Bv hy)

/-- The branch as an implicit graph in independent source coordinates. -/
def independentGraph (d : ℕ) : ImplicitGraph (Space p) (Space q) (Space (p + q)) where
  A := srcIncl p q
  B := unkIncl p q
  v := Bv.value
  F := P.equation
  U := P.sourceDomain
  V := P.ambient
  order := d
  U_open := P.source_open
  V_open := P.ambient_open
  F_smooth := equation_contDiffOn P d
  v_smooth := Bv.smooth.of_le le_top
  maps := fun y hy => by rw [point_eq_append]; exact branch_mem_ambient P Bv hy
  zero := fun y hy => by rw [point_eq_append]; exact Bv.equation y hy
  jacobian := Bv.jacobian
  jacobian_eq := fun y hy => by
    rw [point_eq_append, ← fderiv_unknown_block
      (P.analytic _ (branch_mem_ambient P Bv hy)).differentiableAt]
    exact Bv.actual_jacobian y hy

end Branch

section Path

variable {P : RealRegularImplicitProblem p q} (Bv : RealOrdinaryBranch P) {d : ℕ} {M : ℝ}
  {ι : Type} (T : RealImplicitPathFamily P d M ι) (i : ι)

end Path

end Hilbert16.ImplicitRoots

namespace Hilbert16.Blueprint.Packages

open Set Filter Metric Hilbert16.ImplicitRoots Hilbert16.EliminationNumerics

end Hilbert16.Blueprint.Packages
