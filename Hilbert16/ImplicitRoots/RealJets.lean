import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitDerivativeControl
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitFieldBounds
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathEquation
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealTimeUnknownPoint
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealVectorIndependentJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.ImplicitBounds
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

theorem independent_bound {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (H : RealImplicitFieldBounds P d M) :
    ∀ a, 1 ≤ a → a ≤ d → ∀ y ∈ P.sourceDomain, ‖iteratedFDeriv ℝ a Bv.value y‖ ≤
      boundSeq M (2 * ‖P.linearization.symm.toContinuousLinearMap‖) 1 1 a :=
  (independentGraph P Bv d).bounded hM (by positivity) norm_srcIncl_le norm_unkIncl_le
    (fun y hy => Bv.inverse_bound y hy) (fun y hy j hj1 hj => by
      show ‖iteratedFDeriv ℝ j P.equation (srcIncl p q y + unkIncl p q (Bv.value y))‖ ≤ M
      rw [point_eq_append]
      exact H.derivative j hj1 (by simp only [independentGraph] at hj; omega) y hy _
        (branch_mem_ball P Bv hy))

end Branch

section Path

variable {P : RealRegularImplicitProblem p q} (Bv : RealOrdinaryBranch P) {d : ℕ} {M : ℝ}
  {ι : Type} (T : RealImplicitPathFamily P d M ι) (i : ι)

/-- The source point of a time–unknown input. -/
def pathInput (z : Space (1 + q)) : Space (p + q) :=
  Fin.append (T.path i (z 0)) (fun j => z (Fin.natAdd 1 j))

/-- Time–unknown inputs after the path start whose source point is admitted. -/
def pathDomain : Set (Space (1 + q)) :=
  {z | T.start i < z 0} ∩ pathInput T i ⁻¹' P.ambient

theorem pathInput_contDiffOn :
    ContDiffOn ℝ (d + 1) (pathInput T i) {z : Space (1 + q) | T.start i < z 0} := by
  have h1 : ContDiffOn ℝ (d + 1) (fun z : Space (1 + q) => T.path i (z 0))
      {z : Space (1 + q) | T.start i < z 0} :=
    (T.path_smooth i).comp (contDiff_apply ℝ ℝ (0 : Fin (1 + q))).contDiffOn
      (fun z hz => hz)
  have h2 : ContDiff ℝ (d + 1) (fun z : Space (1 + q) => fun j : Fin q => z (Fin.natAdd 1 j)) :=
    contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _
  have h3 := (appendL ℝ ℝ p q).contDiff.comp_contDiffOn (h1.prodMk h2.contDiffOn)
  refine h3.congr fun z _ => ?_
  simp [pathInput]

theorem pathDomain_open : IsOpen (pathDomain T i) :=
  ((pathInput_contDiffOn T i).continuousOn).isOpen_inter_preimage
    (isOpen_lt continuous_const (continuous_apply _)) P.ambient_open

theorem pathEquation_contDiffOn :
    ContDiffOn ℝ (d + 1) (realImplicitPathEquation P (T.path i)) (pathDomain T i) := by
  have h := (equation_contDiffOn P (d + 1)).comp
    ((pathInput_contDiffOn T i).mono inter_subset_left) (fun z hz => hz.2)
  exact h.congr fun z _ => rfl

theorem pathRoot_mem_ball {u : ℝ} (hu : T.start i < u) :
    Bv.value (T.path i u) ∈ closedBall P.root P.radius :=
  branch_mem_ball P Bv (T.path_room i u hu)

theorem point_mem_pathDomain {u : ℝ} (hu : T.start i < u) :
    Fin.append (fun _ : Fin 1 => u) (Bv.value (T.path i u)) ∈ pathDomain T i := by
  refine ⟨by simpa [append_time_zero] using hu, ?_⟩
  show pathInput T i _ ∈ P.ambient
  simp only [pathInput, append_time_zero, append_time_tail]
  exact branch_mem_ambient P Bv (T.path_room i u hu)

/-- The composed real root along one path as an implicit graph in time. -/
def pathGraph : ImplicitGraph ℝ (Space q) (Space (1 + q)) where
  A := timeIncl q
  B := unkIncl 1 q
  v := fun u => Bv.value (T.path i u)
  F := realImplicitPathEquation P (T.path i)
  U := Ioi (T.start i)
  V := pathDomain T i
  order := d
  U_open := isOpen_Ioi
  V_open := pathDomain_open T i
  F_smooth := (pathEquation_contDiffOn T i).of_le (by exact_mod_cast Nat.le_succ d)
  v_smooth := (Bv.smooth.of_le le_top).comp ((T.path_smooth i).of_le
    (by exact_mod_cast Nat.le_succ d)) (fun u hu => T.path_room i u hu)
  maps := fun u hu => by
    rw [show timeIncl q u = srcIncl 1 q (fun _ => u) from rfl, point_eq_append]
    exact point_mem_pathDomain Bv T i hu
  zero := fun u hu => by
    rw [show timeIncl q u = srcIncl 1 q (fun _ => u) from rfl, point_eq_append,
      realImplicitPathEquation_append]
    exact Bv.equation _ (T.path_room i u hu)
  jacobian := fun u => Bv.jacobian (T.path i u)
  jacobian_eq := fun u hu => by
    rw [show timeIncl q u = srcIncl 1 q (fun _ => u) from rfl, point_eq_append]
    have hd : DifferentiableAt ℝ (realImplicitPathEquation P (T.path i))
        (Fin.append (fun _ : Fin 1 => u) (Bv.value (T.path i u))) :=
      ((pathEquation_contDiffOn T i).contDiffAt ((pathDomain_open T i).mem_nhds
        (point_mem_pathDomain Bv T i hu))).differentiableAt (by simp)
    rw [← fderiv_unknown_block hd]
    have hfun : (fun v => realImplicitPathEquation P (T.path i) (Fin.append (fun _ : Fin 1 => u) v))
        = fun v => P.equation (Fin.append (T.path i u) v) := by
      funext v; exact realImplicitPathEquation_append P _ u v
    rw [hfun]
    exact Bv.actual_jacobian _ (T.path_room i u hu)

theorem pathGraph_point {u : ℝ} :
    (pathGraph Bv T i).point u = realTimeUnknownPoint u (Bv.value (T.path i u)) := by
  show srcIncl 1 q (fun _ => u) + unkIncl 1 q _ = _
  rw [point_eq_append]; rfl

theorem pathGraph_frame_value {u : ℝ} (hu : T.start i < u) {j : ℕ} (hj : j ≤ d + 1)
    (t : Fin j → Fin (1 + q)) :
    iteratedFDeriv ℝ j (realImplicitPathEquation P (T.path i)) ((pathGraph Bv T i).point u)
        (fun k => (realFrame (1 + q)).vec (t k)) =
      realVectorIndependentJet (List.ofFn t) (realImplicitPathEquation P (T.path i))
        (realTimeUnknownPoint u (Bv.value (T.path i u))) := by
  rw [pathGraph_point, realVectorIndependentJet_ofFn (pathDomain_open T i)
    (pathEquation_contDiffOn T i) t (by exact_mod_cast hj)]
  exact point_mem_pathDomain Bv T i hu

theorem pathGraph_field_bound (hM : 0 ≤ M) {u : ℝ} (hu : T.start i < u) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ d) :
    ‖iteratedFDeriv ℝ j (pathGraph Bv T i).F ((pathGraph Bv T i).point u)‖ ≤
      ((1 + q : ℕ) : ℝ) ^ d * M := by
  have h := (realFrame (1 + q)).norm_le
    (iteratedFDeriv ℝ j (realImplicitPathEquation P (T.path i)) ((pathGraph Bv T i).point u)) hM
    (fun t => by
      rw [pathGraph_frame_value Bv T i hu (by omega)]
      exact T.derivative_bound i (List.ofFn t) (by simp; omega) (by simp; omega) u hu _
        (pathRoot_mem_ball Bv T i hu))
  refine h.trans ?_
  simp only [Fintype.card_fin]
  gcongr
  exact_mod_cast Nat.le_add_right 1 q

theorem pathGraph_marked_field (hM : 0 ≤ M) {u : ℝ} (hu : T.start i < u) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ d) (w : Fin j → Space (1 + q)) (k₀ : Fin j)
    (hw : w k₀ ∈ {z : Space (1 + q) | ∀ l, l ≠ 0 → z l = 0}) :
    ‖iteratedFDeriv ℝ j (pathGraph Bv T i).F ((pathGraph Bv T i).point u) w‖ ≤
      ((1 + q : ℕ) : ℝ) ^ d * T.small.value u * ∏ k, ‖w k‖ := by
  have h := (realFrame (1 + q)).norm_apply_le_marked
    (iteratedFDeriv ℝ j (realImplicitPathEquation P (T.path i)) ((pathGraph Bv T i).point u))
    {0} (T.small.nonnegative u)
    (fun t ⟨k, hk⟩ => by
      rw [pathGraph_frame_value Bv T i hu (by omega)]
      refine T.time_small i (List.ofFn t) ?_ (by simp; omega) u hu _
        (pathRoot_mem_ball Bv T i hu)
      rw [List.mem_ofFn]
      exact ⟨k, hk⟩)
    w k₀ (fun l hl => hw l hl)
  refine h.trans ?_
  simp only [Fintype.card_fin]
  have hprod : 0 ≤ ∏ k, ‖w k‖ := by positivity
  have hs := T.small.nonnegative u
  gcongr
  exact_mod_cast Nat.le_add_right 1 q

end Path

end Hilbert16.ImplicitRoots

namespace Hilbert16.Blueprint.Packages

open Set Filter Metric Hilbert16.ImplicitRoots Hilbert16.EliminationNumerics

theorem real_implicit_finite_derivatives_proof {p q : ℕ} (P : RealRegularImplicitProblem p q)
    (B : RealOrdinaryBranch P) (d : ℕ) (M : ℝ) (hM : 0 < M)
    (H : RealImplicitFieldBounds P d M) : Nonempty (RealImplicitDerivativeControl B d M) := by
  set K : ℝ := 2 * ‖P.linearization.symm.toContinuousLinearMap‖ with hKdef
  set Q : ℝ := ((1 + q : ℕ) : ℝ) ^ d with hQdef
  have hK : 0 ≤ K := by positivity
  have hQ : 0 ≤ Q := by positivity
  set C₁ := boundSeq M K 1 1 d
  set C₂ := markSeq (Q * M) K 1 1 Q d
  have hC₁ : 0 ≤ C₁ := boundSeq_nonneg _ _ _ _ _
  have hC₂ : 0 ≤ C₂ := markSeq_nonneg _ _ _ _ _ _
  refine ⟨{
    constant := max C₁ C₂ + 1
    constant_positive := by positivity
    independent := fun a ha had y hy => by
      refine (independent_bound P B hM.le H a ha had y hy).trans ?_
      refine (boundSeq_mono M K 1 1 had).trans ?_
      linarith [le_max_left C₁ C₂]
    path := fun ι T i j a ha had u hu => by
      have hA : ∀ e ∈ (univ : Set ℝ), (pathGraph B T i).A e ∈
          {z : Space (1 + q) | ∀ l, l ≠ 0 → z l = 0} := by
        intro e _ l hl
        show Fin.append (fun _ : Fin 1 => e) (0 : Space q) l = 0
        refine Fin.addCases (fun k hk => ?_) (fun k _ => ?_) l hl
        · exact absurd (by rw [Subsingleton.elim k 0]; rfl) hk
        · simp
      have hmk := (pathGraph B T i).marked (M := Q * M) (K := K) (a := 1) (b := 1) (Q := Q)
        (mul_nonneg hQ hM.le) hK norm_timeIncl_le norm_unkIncl_le hQ
        (fun u hu => B.inverse_bound _ (T.path_room i u hu))
        (fun u hu j hj1 hj => pathGraph_field_bound B T i hM.le hu hj1 hj)
        univ _ hA T.small.value (fun u _ => T.small.nonnegative u)
        (fun u hu j hj1 hj w k₀ hw => pathGraph_marked_field B T i hM.le hu hj1 hj w k₀ hw)
        a ha had u hu (fun _ => 1) ⟨0, ha⟩ trivial
      have hcd : ContDiffAt ℝ a (fun v => B.value (T.path i v)) u :=
        (((pathGraph B T i).v_smooth.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le
          (by exact_mod_cast had))
      rw [realJet_component hcd j]
      simp only [Real.norm_eq_abs, norm_one, Finset.prod_const_one, mul_one,
        Complex.norm_real] at hmk ⊢
      calc |iteratedFDeriv ℝ a (fun v => B.value (T.path i v)) u (fun _ => 1) j|
          ≤ ‖iteratedFDeriv ℝ a (fun v => B.value (T.path i v)) u (fun _ => 1)‖ := by
            simpa [Real.norm_eq_abs] using
              norm_le_pi_norm (iteratedFDeriv ℝ a (fun v => B.value (T.path i v)) u
                (fun _ => 1)) j
        _ ≤ markSeq (Q * M) K 1 1 Q a * T.small.value u := hmk
        _ ≤ (max C₁ C₂ + 1) * T.small.value u := by
            gcongr
            · exact T.small.nonnegative u
            · refine (markSeq_mono _ _ _ _ _ had).trans ?_
              linarith [le_max_right C₁ C₂] }⟩

#print axioms Hilbert16.Blueprint.Packages.real_implicit_finite_derivatives_proof

end Hilbert16.Blueprint.Packages
