import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.L3CellFacts
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Ordinary centers for the small-slope cover

The ordinary blocks of actual parameters are bounded, so their closure is
compact. Actual blocks carry the factor room and the normalization; both
pass to limits of actual blocks, so every point of the closure is a center
of a straightening cell.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Actual parameters with nonempty region fiber. -/
def l3Params {ε : ℝ} (N : AnnulusData P ε) : Set (Space a) :=
  {p | ∃ z : Plane, Fin.append p (planeCoordinates z) ∈ P.region}

/-- The compact set of ordinary blocks. -/
def l3OrdSet {ε : ℝ} (N : AnnulusData P ε) : Set (Space N.factor.ordinaryCount) :=
  closure (N.factor.ordinary '' l3Params N)

/-- Actual ordinary blocks carry the factor room. -/
theorem l3_actual_room {ε : ℝ} (N : AnnulusData P ε) (p : Space a) (hp : p ∈ l3Params N) :
    ball (cellCenter (r := N.profiles.count) (N.factor.ordinary p)) (2 * N.factor.radius) ⊆
      N.factor.field.domain := by
  obtain ⟨z, hz⟩ := hp
  have h := N.room _ hz
  simp only [append_castAdd_param] at h
  exact h

/-- The factor is normalized at actual ordinary blocks. -/
theorem l3_actual_norm {ε : ℝ} (N : AnnulusData P ε) (p : Space a) (hp : p ∈ l3Params N) :
    N.factor.field.realValue (Fin.append (Fin.append (N.factor.ordinary p)
      (0 : Space N.profiles.count)) (fun _ : Fin 1 => (0 : ℝ))) = 1 := by
  obtain ⟨z, hz⟩ := hp
  have h := N.normalized _ hz
  simp only [append_castAdd_param] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- Real cell centers are no farther apart than their ordinary blocks. -/
theorem dist_cellCenter_le {k r : ℕ} (q q' : Space k) :
    dist (cellCenter (r := r) q) (cellCenter (r := r) q') ≤ dist q q' := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : cellCenter (r := r) q - cellCenter (r := r) q' =
      complexify (Fin.append (Fin.append (q - q') (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ))) := by
    ext l
    refine Fin.addCases (fun m => ?_) (fun m => ?_) l
    · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
      · simp [cellCenter, complexify, Complex.ofReal_sub]
      · simp [cellCenter, complexify]
    · simp [cellCenter, complexify]
  rw [hsub, norm_complexify]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
    · simp only [Fin.append_left]
      exact norm_le_pi_norm (q - q') n
    · simp
  · simp

/-- The ordinary-block set is compact. -/
theorem l3OrdSet_compact {ε : ℝ} (N : AnnulusData P ε) : IsCompact (l3OrdSet N) := by
  obtain ⟨M, hM⟩ := N.ordinary_bound
  apply isCompact_of_isClosed_isBounded isClosed_closure
  rw [isBounded_iff_subset_closedBall 0]
  refine ⟨M, fun q hq => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have hclosed : IsClosed {q : Space N.factor.ordinaryCount | ‖q‖ ≤ M} :=
    isClosed_le continuous_norm continuous_const
  have hsub : N.factor.ordinary '' l3Params N ⊆ {q : Space N.factor.ordinaryCount | ‖q‖ ≤ M} := by
    rintro _ ⟨p, ⟨z, hz⟩, rfl⟩
    have h := hM _ hz
    simp only [append_castAdd_param] at h
    exact h
  exact closure_minimal hsub hclosed hq

set_option maxHeartbeats 1000000 in
/-- Limits of actual ordinary blocks carry a factor room and the factor
normalization. -/
theorem l3_closure_facts {ε : ℝ} (N : AnnulusData P ε) (q : Space N.factor.ordinaryCount)
    (hq : q ∈ l3OrdSet N) :
    ball (cellCenter (r := N.profiles.count) q) N.factor.radius ⊆ N.factor.field.domain ∧
      N.factor.field.realValue (Fin.append (Fin.append q (0 : Space N.profiles.count))
        (fun _ : Fin 1 => (0 : ℝ))) = 1 := by
  have hR := N.factor.radius_positive
  set U : Set (Space N.factor.ordinaryCount) :=
    {q' | ∃ p ∈ l3Params N, dist q' (N.factor.ordinary p) < N.factor.radius} with hU
  have hUroom : ∀ q' ∈ U, ball (cellCenter (r := N.profiles.count) q') N.factor.radius ⊆
      N.factor.field.domain := by
    rintro q' ⟨p, hp, hd⟩ w hw
    apply l3_actual_room N p hp
    rw [mem_ball] at hw ⊢
    have h1 := dist_cellCenter_le (r := N.profiles.count) q' (N.factor.ordinary p)
    have h2 := dist_triangle w (cellCenter (r := N.profiles.count) q')
      (cellCenter (r := N.profiles.count) (N.factor.ordinary p))
    linarith
  have hUopen : IsOpen U := by
    have : U = ⋃ p ∈ l3Params N, ball (N.factor.ordinary p) N.factor.radius := by
      ext q'
      simp only [hU, mem_setOf_eq, mem_iUnion, mem_ball, exists_prop]
    rw [this]
    exact isOpen_biUnion fun p _ => isOpen_ball
  have hqU : q ∈ U := by
    obtain ⟨_, ⟨p, hp, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hq N.factor.radius hR
    exact ⟨p, hp, hd⟩
  refine ⟨hUroom q hqU, ?_⟩
  have hcc : Continuous (fun q' : Space N.factor.ordinaryCount =>
      cellCenter (r := N.profiles.count) q') := by
    unfold cellCenter complexify
    refine continuous_pi fun j => Complex.continuous_ofReal.comp ?_
    refine Fin.addCases (fun m => ?_) (fun m => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) m
      · simp only [Fin.append_left]; exact continuous_apply l
      · simp only [Fin.append_left, Fin.append_right]; exact continuous_const
    · simp only [Fin.append_right]; exact continuous_const
  have hdom : ∀ q' ∈ U, cellCenter (r := N.profiles.count) q' ∈ N.factor.field.domain :=
    fun q' hq' => hUroom q' hq' (mem_ball_self hR)
  have hcont : ContinuousOn (fun q' : Space N.factor.ordinaryCount =>
      (N.factor.field.value (cellCenter (r := N.profiles.count) q')).re) U :=
    Complex.continuous_re.comp_continuousOn
      (N.factor.field.analytic.continuousOn.comp hcc.continuousOn hdom)
  have hcat := hcont.continuousAt (hUopen.mem_nhds hqU)
  have hmem := mem_closure_image hcat hq
  have himg : (fun q' : Space N.factor.ordinaryCount =>
      (N.factor.field.value (cellCenter (r := N.profiles.count) q')).re) ''
      (N.factor.ordinary '' l3Params N) ⊆ {1} := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact l3_actual_norm N p hp
  have h1 := closure_mono himg hmem
  rw [closure_singleton] at h1
  exact h1

#print axioms l3_closure_facts

end Hilbert16.TerminalAnnuli
