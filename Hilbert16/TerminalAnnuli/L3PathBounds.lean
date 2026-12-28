import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorAnalytic
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3Links
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3Recover
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Pointwise bounds for small original profiles

If the ordinary block lies within half a straightening radius of the cell
center and all original profiles are below `ε`, with `ε` at most half the
straightening radius and `ε e^{2πDβmax}` below the inverse and fast radii,
then the original factor arguments lie in the room, the slow profiles lie in
the inverse ball, and the straightened profiles (those of the straightened
state) lie in the domain of the straightened factor.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- Smallness of the original profiles for a cell. -/
structure PathSmall (ε : ℝ) : Prop where
  pos : 0 < ε
  half : ε ≤ T.δ / 2
  exp_small : ε * Real.exp (T.βmax * (2 * π * T.D)) ≤ min T.r0 T.rF / 2

variable {T}

theorem slowRestrict_norm_le {X : ComplexSpace r} {b : ℝ} (hb : 0 ≤ b) (hX : ∀ j, ‖X j‖ ≤ b) :
    ‖slowRestrict S0 X‖ ≤ b :=
  (pi_norm_le_iff_of_nonneg hb).mpr fun _ => hX _

theorem curve_mem {ε : ℝ} (hs : T.PathSmall ε) (ord : Space k)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) (X : Space r) (hX : ∀ j, |X j| < ε) :
    Fin.append (complexify ord) (slowRestrict S0 (complexify X)) ∈
      ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ := by
  have hδ := T.δ_pos
  refine (append_mem_ball_iff _ _ _ _ hδ).mpr ⟨ball_subset_ball (by linarith) hord, ?_⟩
  rw [mem_ball, dist_zero_right]
  refine lt_of_le_of_lt (slowRestrict_norm_le hs.pos.le fun j => ?_) (by linarith [hs.half])
  simp only [complexify, Complex.norm_real, Real.norm_eq_abs]
  exact (hX j).le

theorem slow_half {ε : ℝ} (hs : T.PathSmall ε) (X : Space r) (hX : ∀ j, |X j| < ε) :
    ‖slowRestrict S0 (complexify X)‖ ≤ T.δ / 2 :=
  le_trans (slowRestrict_norm_le hs.pos.le fun j => by
    simp only [complexify, Complex.norm_real, Real.norm_eq_abs]; exact (hX j).le) hs.half

/-- The original factor arguments lie in the cell room. -/
theorem args_mem {ε : ℝ} (hs : T.PathSmall ε) (ord : Space k)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) (X : Space r) (hX : ∀ j, |X j| < ε) :
    complexify (Fin.append (Fin.append ord X) (fun _ : Fin 1 => (0 : ℝ))) ∈ T.F.domain := by
  have hδ := T.δ_pos
  have hδρ := T.δ_le
  have hρ := T.ρ_pos
  apply T.room
  have hw : slowArgs S0 (Fin.append T.o0 (0 : ComplexSpace S0.card)) =
      Fin.append (Fin.append T.o0 (0 : ComplexSpace r)) (fun _ : Fin 1 => (0 : ℂ)) := by
    rw [slowArgs_append, slowEmbed_zero]
  have hd : dist (complexify (Fin.append (Fin.append ord X) (fun _ : Fin 1 => (0 : ℝ))))
      (slowArgs S0 (Fin.append T.o0 (0 : ComplexSpace S0.card))) < T.ρ := by
    rw [hw, dist_eq_norm, pi_norm_lt_iff hρ]
    intro i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) l
      · have h1 : ‖complexify ord - T.o0‖ < T.δ / 2 := by
          rw [mem_ball, dist_eq_norm] at hord; exact hord
        have h2 := lt_of_le_of_lt (norm_le_pi_norm (complexify ord - T.o0) m) h1
        simp only [complexify, Pi.sub_apply, Fin.append_left] at h2 ⊢
        linarith
      · have h2 := hX m
        simp only [complexify, Pi.sub_apply, Fin.append_left, Fin.append_right, Pi.zero_apply,
          sub_zero, Complex.norm_real, Real.norm_eq_abs]
        linarith [hs.half]
    · simp only [complexify, Pi.sub_apply, Fin.append_right, Complex.ofReal_zero, sub_self,
        norm_zero]
      exact hρ
  rw [mem_ball]
  calc dist _ T.c ≤ dist _ (slowArgs S0 (Fin.append T.o0 (0 : ComplexSpace S0.card))) +
        dist (slowArgs S0 (Fin.append T.o0 (0 : ComplexSpace S0.card))) T.c :=
        dist_triangle _ _ _
    _ < T.ρ + T.ρ := add_lt_add_of_lt_of_le hd T.center
    _ = 2 * T.ρ := by ring

/-- The state shift at small profiles is bounded. -/
theorem shift_norm {ε : ℝ} (hs : T.PathSmall ε) (ord : Space k)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) (X : Space r) (hX : ∀ j, |X j| < ε) :
    ‖stateShift T.F S0 T.D T.Ws (Fin.append (complexify ord) (slowRestrict S0 (complexify X)))‖
      ≤ 2 * π * T.D :=
  (stateShift_facts T.F S0 T.c T.ρ T.ρ_pos T.room T.sym _ T.hw0r T.center T.norm
    (fun i => by simp) T.D T.Ws).2.2.2.2.2.2.1 _ (curve_mem hs ord hord X hX)

/-- Straightened profiles of small profiles are small. -/
theorem straighten_small_half {ε : ℝ} (hs : T.PathSmall ε) (ord : Space k)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) (X : Space r) (hX : ∀ j, |X j| < ε)
    (j : Fin r) :
    ‖T.straighten (complexify ord) (complexify X) j‖ < min T.r0 T.rF / 2 := by
  have hsh := shift_norm hs ord hord X hX
  have hβnn := T.βmax_nonneg
  simp only [straighten, norm_mul, complexify, Complex.norm_real, Real.norm_eq_abs]
  have he : ‖Complex.exp ((T.β j : ℂ) * stateShift T.F S0 T.D T.Ws
      (Fin.append (complexify ord) (slowRestrict S0 (complexify X))))‖ ≤
      Real.exp (T.βmax * (2 * π * T.D)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc ((T.β j : ℂ) * stateShift T.F S0 T.D T.Ws _).re ≤
          ‖(T.β j : ℂ) * stateShift T.F S0 T.D T.Ws
            (Fin.append (complexify ord) (slowRestrict S0 (complexify X)))‖ :=
          Complex.re_le_norm _
      _ = |T.β j| * ‖stateShift T.F S0 T.D T.Ws
            (Fin.append (complexify ord) (slowRestrict S0 (complexify X)))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ T.βmax * (2 * π * T.D) := mul_le_mul (T.β_le j) hsh (norm_nonneg _) hβnn
  have hpos : 0 < ‖Complex.exp ((T.β j : ℂ) * stateShift T.F S0 T.D T.Ws
      (Fin.append (complexify ord) (slowRestrict S0 (complexify X))))‖ :=
    norm_pos_iff.mpr (Complex.exp_ne_zero _)
  calc |X j| * ‖Complex.exp ((T.β j : ℂ) * stateShift T.F S0 T.D T.Ws
        (Fin.append (complexify ord) (slowRestrict S0 (complexify X))))‖
      < ε * ‖Complex.exp ((T.β j : ℂ) * stateShift T.F S0 T.D T.Ws
        (Fin.append (complexify ord) (slowRestrict S0 (complexify X))))‖ :=
        mul_lt_mul_of_pos_right (hX j) hpos
    _ ≤ ε * Real.exp (T.βmax * (2 * π * T.D)) :=
        mul_le_mul_of_nonneg_left he hs.pos.le
    _ ≤ min T.r0 T.rF / 2 := hs.exp_small

theorem straighten_small {ε : ℝ} (hs : T.PathSmall ε) (ord : Space k)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) (X : Space r) (hX : ∀ j, |X j| < ε)
    (j : Fin r) :
    ‖T.straighten (complexify ord) (complexify X) j‖ < min T.r0 T.rF := by
  have h := straighten_small_half hs ord hord X hX j
  have hm : 0 < min T.r0 T.rF := lt_min T.r0_pos T.rF_pos
  linarith

theorem straighten_slow_small {ε : ℝ} (hs : T.PathSmall ε) (ord : Space k)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) (X : Space r) (hX : ∀ j, |X j| < ε) :
    ‖slowRestrict S0 (T.straighten (complexify ord) (complexify X))‖ < T.r0 := by
  rw [pi_norm_lt_iff T.r0_pos]
  intro i
  exact lt_of_lt_of_le (straighten_small hs ord hord X hX _) (min_le_left _ _)

theorem straighten_slow_half {ε : ℝ} (hs : T.PathSmall ε) (ord : Space k)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) (X : Space r) (hX : ∀ j, |X j| < ε) :
    ‖slowRestrict S0 (T.straighten (complexify ord) (complexify X))‖ < T.r0 / 2 := by
  rw [pi_norm_lt_iff (by linarith [T.r0_pos])]
  intro i
  have h := straighten_small_half hs ord hord X hX ((S0.orderIsoOfFin rfl) i).1
  have hm : min T.r0 T.rF / 2 ≤ T.r0 / 2 := by linarith [min_le_left T.r0 T.rF]
  exact lt_of_lt_of_le h hm

/-- The profiles of the straightened state are the straightened profiles. -/
theorem straighten_traj (aq βq : Fin r → ℚ) (hβq : ∀ j, (βq j : ℝ) = T.β j)
    (ha0 : ∀ j ∈ S0, aq j = 0) (ord : Space k) (hord : complexify ord ∈ ball T.o0 (T.δ / 2))
    (χ : Space r) (θ v : ℝ)
    (hXs : ‖slowRestrict S0 (complexify (logTrajProfiles aq βq χ θ v))‖ ≤ T.δ / 2) :
    complexify (logTrajProfiles aq βq χ θ (T.straightState ord χ v)) =
      T.straighten (complexify ord) (complexify (logTrajProfiles aq βq χ θ v)) := by
  have hδ := T.δ_pos
  have hcurve := T.slowCurve_eq aq βq hβq ha0 ord χ θ v
  have hw : slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v ∈
      ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ := by
    rw [hcurve]
    exact (append_mem_ball_iff _ _ _ _ hδ).mpr ⟨ball_subset_ball (by linarith) hord,
      by rw [mem_ball, dist_zero_right]; linarith [hXs]⟩
  have hreal := T.stateShift_real ord χ v hw
  rw [hcurve] at hreal
  funext j
  simp only [straighten, complexify, logTrajProfiles, straightState]
  rw [← hcurve] at hreal ⊢
  rw [hreal]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  rw [← hβq]
  push_cast
  simp only [Complex.ofReal_re]
  ring

/-- The straightened arguments of small profiles lie in the straightened domain. -/
theorem straight_args_mem {ε : ℝ} (hs : T.PathSmall ε) (aq βq : Fin r → ℚ)
    (hβq : ∀ j, (βq j : ℝ) = T.β j) (ha0 : ∀ j ∈ S0, aq j = 0) (ord : Space k)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) (χ : Space r) (θ v : ℝ)
    (hX : ∀ j, |logTrajProfiles aq βq χ θ v j| < ε) :
    complexify (Fin.append (Fin.append ord
      (logTrajProfiles aq βq χ θ (T.straightState ord χ v))) (fun _ : Fin 1 => (0 : ℝ))) ∈
      T.dom := by
  have hst := T.straighten_traj aq βq hβq ha0 ord hord χ θ v
    (slow_half hs _ hX)
  rw [complexify_append, complexify_append, hst]
  have hz : complexify (fun _ : Fin 1 => (0 : ℝ)) = fun _ : Fin 1 => (0 : ℂ) := by
    funext; simp [complexify]
  rw [hz]
  refine l3_args_mem T _ ?_ _ (fun j => straighten_small hs ord hord _ hX j)
  rw [mem_ball, dist_eq_norm] at hord; exact hord

#print axioms args_mem
#print axioms straighten_small
#print axioms straighten_traj
#print axioms straight_args_mem

end L3Setup

end Hilbert16.TerminalAnnuli
