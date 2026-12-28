import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathEquation
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealTimeUnknownPoint
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.ImplicitRoots.ImplicitBounds
import Hilbert16.ImplicitRoots.RealJets
/-! # Time derivatives of the real branch on a local path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.EliminationNumerics
open scoped Topology

section TimePath

variable {p q : ℕ} {P : RealRegularImplicitProblem p q}
  (B : RealOrdinaryBranch P) {S : ℝ → Space p} {U : Set ℝ} (openU : IsOpen U)
  {d : ℕ} (smooth : ContDiffOn ℝ (d + 1) S U) (admitted : MapsTo S U P.sourceDomain)

private def timeInput (S : ℝ → Space p) (z : Space (1 + q)) : Space (p + q) :=
  Fin.append (S (z 0)) (fun j => z (Fin.natAdd 1 j))

private def timeRoom : Set (Space (1 + q)) :=
  {z | z 0 ∈ U} ∩ timeInput S ⁻¹' P.ambient

include smooth in
private theorem timeInput_smooth :
    ContDiffOn ℝ (d + 1) (timeInput (q := q) S) {z | z 0 ∈ U} := by
  have source := smooth.comp (contDiff_apply ℝ ℝ (0 : Fin (1 + q))).contDiffOn
    (fun z hz => hz)
  have unknown : ContDiff ℝ (d + 1) (fun z : Space (1 + q) => fun j : Fin q => z (Fin.natAdd 1 j)) :=
    contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _
  refine ((appendL ℝ ℝ p q).contDiff.comp_contDiffOn
    (source.prodMk unknown.contDiffOn)).congr (fun z _ => ?_)
  exact (appendL_apply ℝ ℝ p q (S (z 0), fun j => z (Fin.natAdd 1 j))).symm

include openU smooth in
private theorem timeRoom_open : IsOpen (timeRoom (P := P) (S := S) (U := U)) :=
  (timeInput_smooth (q := q) smooth).continuousOn.isOpen_inter_preimage
    (openU.preimage (continuous_apply _)) P.ambient_open

include smooth in
private theorem equation_smooth :
    ContDiffOn ℝ (d + 1) (realImplicitPathEquation P S) (timeRoom (P := P) (S := S) (U := U)) :=
  ((equation_contDiffOn P (d + 1)).comp
    ((timeInput_smooth (q := q) smooth).mono inter_subset_left) (fun _ hz => hz.2)).congr
      (fun _ _ => rfl)

include admitted in
private theorem timePoint_mem {u : ℝ} (hu : u ∈ U) :
    realTimeUnknownPoint u (B.value (S u)) ∈ timeRoom (P := P) (S := S) (U := U) := by
  refine ⟨?_, ?_⟩
  · show Fin.append (fun _ : Fin 1 => u) (B.value (S u)) 0 ∈ U
    rwa [append_time_zero]
  · change timeInput S (Fin.append (fun _ : Fin 1 => u) (B.value (S u))) ∈ P.ambient
    simp only [timeInput, append_time_zero, append_time_tail]
    exact branch_mem_ambient P B (admitted hu)

private def localTimeGraph : ImplicitGraph ℝ (Space q) (Space (1 + q)) where
  A := timeIncl q
  B := unkIncl 1 q
  v := fun u => B.value (S u)
  F := realImplicitPathEquation P S
  U := U
  V := timeRoom (P := P) (S := S) (U := U)
  order := d
  U_open := openU
  V_open := timeRoom_open openU smooth
  F_smooth := (equation_smooth (P := P) smooth).of_le (by exact_mod_cast Nat.le_succ d)
  v_smooth := (B.smooth.of_le le_top).comp (smooth.of_le (by exact_mod_cast Nat.le_succ d)) admitted
  maps := fun u hu => by
    rw [show timeIncl q u = srcIncl 1 q (fun _ => u) from rfl, point_eq_append]
    exact timePoint_mem B admitted hu
  zero := fun u hu => by
    rw [show timeIncl q u = srcIncl 1 q (fun _ => u) from rfl, point_eq_append,
      realImplicitPathEquation_append]
    exact B.equation _ (admitted hu)
  jacobian := fun u => B.jacobian (S u)
  jacobian_eq := fun u hu => by
    rw [show timeIncl q u = srcIncl 1 q (fun _ => u) from rfl, point_eq_append]
    have hd : DifferentiableAt ℝ (realImplicitPathEquation P S)
        (Fin.append (fun _ : Fin 1 => u) (B.value (S u))) :=
      ((equation_smooth (P := P) smooth).contDiffAt ((timeRoom_open (P := P) openU smooth).mem_nhds
        (timePoint_mem B admitted hu))).differentiableAt (by simp)
    rw [← fderiv_unknown_block hd]
    have same : (fun v => realImplicitPathEquation P S (Fin.append (fun _ : Fin 1 => u) v))
        = fun v => P.equation (Fin.append (S u) v) := by
      funext v
      exact realImplicitPathEquation_append P S u v
    rw [same]
    exact B.actual_jacobian _ (admitted hu)

private theorem localTimeGraph_point (u : ℝ) :
    (localTimeGraph B openU smooth admitted).point u = realTimeUnknownPoint u (B.value (S u)) :=
  point_eq_append _ _

private def timeLine (q : ℕ) : Set (Space (1 + q)) :=
  {x | ∀ i, i ≠ 0 → x i = 0}

private theorem timeIncl_mem_timeLine (u : ℝ) : timeIncl q u ∈ timeLine q := by
  intro i hi
  show Fin.append (fun _ : Fin 1 => u) (0 : Space q) i = 0
  refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) i hi
  · exact (hj (by rw [Subsingleton.elim j 0]; rfl)).elim
  · simp

include openU smooth admitted in
/-- A time derivative of the real solution is bounded by the small time
derivatives of the composed equation. The ordinary and free factors
are paid in the equation's own time and unknown variables.
Source: `04-calculus.tex:695–712,795–819,847–854`. -/
theorem realBranch_timeJet_le {M Q : ℝ} (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (small : ℝ → ℝ) (nonneg : ∀ u ∈ U, 0 ≤ small u)
    (bound : ∀ u ∈ U, ∀ j, 1 ≤ j → j ≤ d →
      ‖iteratedFDeriv ℝ j (realImplicitPathEquation P S) (realTimeUnknownPoint u (B.value (S u)))‖ ≤ M)
    (marked : ∀ u ∈ U, ∀ j, 1 ≤ j → j ≤ d → ∀ (w : Fin j → Space (1 + q)) (i : Fin j),
      (∀ l, l ≠ 0 → w i l = 0) →
      ‖iteratedFDeriv ℝ j (realImplicitPathEquation P S) (realTimeUnknownPoint u (B.value (S u))) w‖ ≤
        Q * small u * ∏ l, ‖w l‖)
    {a : ℕ} (positive : 1 ≤ a) (within : a ≤ d) {u : ℝ} (hu : u ∈ U) (i : Fin q) :
    ‖realJet a (fun t => (B.value (S t) i : ℂ)) u‖ ≤
      markSeq M (2 * ‖P.linearization.symm.toContinuousLinearMap‖) 1 1 Q d * small u := by
  let G := localTimeGraph B openU smooth admitted
  have hd : ContDiffAt ℝ a (B.value ∘ S) u :=
    (G.v_smooth.contDiffAt (openU.mem_nhds hu)).of_le (by exact_mod_cast within)
  have hb (t : ℝ) (ht : t ∈ U) (j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d) :
      ‖iteratedFDeriv ℝ j G.F (G.point t)‖ ≤ M := by
    rw [show G.point t = realTimeUnknownPoint t (B.value (S t)) from
      localTimeGraph_point B openU smooth admitted t]
    exact bound t ht j hj hjd
  have hs (t : ℝ) (ht : t ∈ U) (j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d)
      (w : Fin j → Space (1 + q)) (l : Fin j) (hl : w l ∈ timeLine q) :
      ‖iteratedFDeriv ℝ j G.F (G.point t) w‖ ≤ Q * small t * ∏ r, ‖w r‖ := by
    rw [show G.point t = realTimeUnknownPoint t (B.value (S t)) from
      localTimeGraph_point B openU smooth admitted t]
    exact marked t ht j hj hjd w l hl
  have h := G.marked (K := 2 * ‖P.linearization.symm.toContinuousLinearMap‖)
    (a := 1) (b := 1) hM (by positivity) norm_timeIncl_le norm_unkIncl_le hQ
    (fun t ht => B.inverse_bound _ (admitted ht)) hb univ (timeLine q)
    (fun t _ => timeIncl_mem_timeLine t) small nonneg hs a positive within u hu (fun _ => 1)
    ⟨0, positive⟩ trivial
  have observe := realJet_component hd i
  change realJet a (fun t => (B.value (S t) i : ℂ)) u = _ at observe
  rw [observe]
  let jet := iteratedFDeriv ℝ a (B.value ∘ S) u (fun _ => 1)
  let K := 2 * ‖P.linearization.symm.toContinuousLinearMap‖
  have observeGraph : G.v = B.value ∘ S := rfl
  rw [observeGraph] at h
  have rootBound : ‖jet‖ ≤ markSeq M K 1 1 Q a * small u := by
    simpa only [jet, K, norm_one, Finset.prod_const_one, mul_one] using h
  calc
    _ = ‖jet i‖ := Complex.norm_real _
    _ ≤ ‖jet‖ := norm_le_pi_norm jet i
    _ ≤ markSeq M K 1 1 Q a * small u := rootBound
    _ ≤ _ := mul_le_mul_of_nonneg_right (markSeq_mono M K 1 1 Q within) (nonneg u hu)

end TimePath

#print axioms realBranch_timeJet_le

end Hilbert16.CleanRoom
