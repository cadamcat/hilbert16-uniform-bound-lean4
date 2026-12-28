import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorAnalytic
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3PathIdent
import Hilbert16.TerminalAnnuli.L3Recover
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The straightened logarithmic equation along actual paths

Along a logarithmic state path `v` of the original factor, whose slow
profiles stay in the straightening ball, the straightened state
`ṽ = v + h` solves the logarithmic equation of the straightened factor with
amplitude `A / b`, where `b` is the orbit average at the slow profiles; the
straightened profiles are the logarithmic profiles of `ṽ`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- A real-symmetric function is real at conjugation-fixed points. -/
theorem real_of_conj {m : ℕ} {g : ComplexSpace m → ℂ} {z : ComplexSpace m} (hz : conjV z = z)
    (hg : g (conjV z) = conj (g z)) : g z = ((g z).re : ℂ) := by
  rw [hz] at hg
  apply Complex.ext
  · simp
  · have := congrArg Complex.im hg
    simp only [Complex.conj_im] at this
    simp; linarith

/-- Real slow coefficients. -/
def slowRestrictR (χ : Space r) : Space S0.card := fun i => χ ((S0.orderIsoOfFin rfl i).1)

/-- The slow curve is the slow part of the logarithmic profiles. -/
theorem slowCurve_eq (aq βq : Fin r → ℚ) (hβq : ∀ j, (βq j : ℝ) = T.β j)
    (ha0 : ∀ j ∈ S0, aq j = 0) (ord : Space k) (χ : Space r) (θ v : ℝ) :
    slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws v =
      Fin.append (complexify ord) (slowRestrict S0 (complexify (logTrajProfiles aq βq χ θ v))) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp [slowCurve, complexify]
  · simp only [slowCurve, complexify, Fin.append_right, slowRestrict, logTrajProfiles,
      slowRestrictR]
    have hj := (S0.orderIsoOfFin rfl l).2
    rw [ha0 _ hj, hβq, T.β_slow l, slowBeta]
    push_cast
    ring_nf

/-- The slow straightening facts on the straightening ball. -/
theorem straight_facts :
    let U := ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ
    let f := fun w => (slowFactor T.F S0 w)⁻¹
    AnalyticOnNhd ℂ (straightAvg (slowWeights T.Ws) f) U ∧
      AnalyticOnNhd ℂ (straightPrim (slowWeights T.Ws) f) U ∧
      (∀ x ∈ U, f x = straightAvg (slowWeights T.Ws) f x +
        torusEuler (slowWeights T.Ws) (straightPrim (slowWeights T.Ws) f) x) ∧
      (∀ x ∈ U, torusEuler (slowWeights T.Ws) (straightAvg (slowWeights T.Ws) f) x = 0) ∧
      (∀ x ∈ U, straightAvg (slowWeights T.Ws) f x ≠ 0) ∧
      (∀ x ∈ U, straightAvg (slowWeights T.Ws) f (conjV x) =
        conj (straightAvg (slowWeights T.Ws) f x)) := by
  intro U f
  obtain ⟨_, hbA, hHA, hdec, hEb, hb1, _⟩ :=
    slow_straightening T.F S0 T.c T.ρ T.ρ_pos T.room _ T.center T.norm (fun i => by simp) T.Ws
  obtain ⟨_, _, _, _, hbsym, _, _, _⟩ := stateShift_facts T.F S0 T.c T.ρ T.ρ_pos T.room T.sym _
    T.hw0r T.center T.norm (fun i => by simp) T.D T.Ws
  refine ⟨hbA, hHA, hdec, hEb, fun x hx h => ?_, hbsym⟩
  have := hb1 x hx
  rw [h, zero_sub, norm_neg, norm_one] at this
  norm_num at this

/-- The straightened logarithmic equation at a point of an actual path. -/
theorem path_ode (aq βq : Fin r → ℚ) (hβq : ∀ j, (βq j : ℝ) = T.β j)
    (ha0 : ∀ j ∈ S0, aq j = 0) (ord : Space k) (hord : complexify ord ∈ ball T.o0 (T.δ / 2))
    (χ : Space r) (A : ℝ) (v : ℝ → ℝ) (θ : ℝ)
    (hv : HasDerivAt v (A * T.F.realValue (Fin.append (Fin.append ord
      (logTrajProfiles aq βq χ θ (v θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hFd : complexify (Fin.append (Fin.append ord (logTrajProfiles aq βq χ θ (v θ)))
      (fun _ : Fin 1 => (0 : ℝ))) ∈ T.F.domain)
    (hXs : ‖slowRestrict S0 (complexify (logTrajProfiles aq βq χ θ (v θ)))‖ ≤ T.δ / 2)
    (hY : ‖slowRestrict S0 (T.straighten (complexify ord)
      (complexify (logTrajProfiles aq βq χ θ (v θ))))‖ < T.r0) :
    HasDerivAt (fun θ => v θ + (stateShift T.F S0 T.D T.Ws
        (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (v θ))).re)
      ((A / (straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
          (Fin.append (complexify ord) (slowRestrict S0
            (complexify (logTrajProfiles aq βq χ θ (v θ)))))).re) *
        T.field.realValue (Fin.append (Fin.append ord (logTrajProfiles aq βq χ θ
          (v θ + (stateShift T.F S0 T.D T.Ws (Fin.append (complexify ord) (slowRestrict S0
            (complexify (logTrajProfiles aq βq χ θ (v θ)))))).re))) (fun _ : Fin 1 => (0 : ℝ)))) θ := by
  set X := logTrajProfiles aq βq χ θ (v θ) with hXdef
  set w := Fin.append (complexify ord) (slowRestrict S0 (complexify X)) with hwdef
  have hδ := T.δ_pos
  have hcurve : slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (v θ) = w :=
    T.slowCurve_eq aq βq hβq ha0 ord χ θ (v θ)
  have hwU : w ∈ ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ :=
    (append_mem_ball_iff _ _ _ _ hδ).mpr ⟨ball_subset_ball (by linarith) hord,
      by rw [mem_ball, dist_zero_right]; linarith⟩
  obtain ⟨hbA, hHA, hdec, hEb, hb0, hbsym⟩ := T.straight_facts
  have hz := straight_state_hasDerivAt ord (slowRestrictR (S0 := S0) χ) T.D T.D_pos T.Ws hbA hHA
    hdec hEb hb0 v _ θ hv (by rw [hcurve]; exact hwU)
  have hre := (Complex.reCLM.hasFDerivAt (x := _)).comp_hasDerivAt θ hz
  -- realness at the real point `w`
  have hwr : conjV w = w := by
    rw [hwdef, ← append_conjV]
    congr 1
    · exact conjV_complexify ord
    · funext i; simp [slowRestrict, conjV, complexify]
  obtain ⟨hsd, -, -⟩ := T.slow_facts w hwU
  have hSsym : slowFactor T.F S0 (conjV w) = conj (slowFactor T.F S0 w) := by
    unfold slowFactor
    rw [slowArgs_conjV]
    exact T.sym _ hsd (by rw [← slowArgs_conjV, hwr]; exact hsd)
  have hSr := real_of_conj hwr hSsym
  have hbr := real_of_conj hwr (hbsym w hwU)
  obtain ⟨-, -, -, -, -, hshsym, -, -⟩ := stateShift_facts T.F S0 T.c T.ρ T.ρ_pos T.room T.sym _
    T.hw0r T.center T.norm (fun i => by simp) T.D T.Ws
  have hhr := real_of_conj hwr (hshsym w hwU)
  -- the right-hand side through the recovery identity
  have hstr : complexify (logTrajProfiles aq βq χ θ (v θ + (stateShift T.F S0 T.D T.Ws w).re)) =
      T.straighten (complexify ord) (complexify X) := by
    funext j
    simp only [complexify, straighten, hXdef, logTrajProfiles]
    rw [← hwdef, hhr, hβq]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    simp only [Complex.ofReal_re]
    congr 2
    ring
  have hval : T.field.realValue (Fin.append (Fin.append ord (logTrajProfiles aq βq χ θ
      (v θ + (stateShift T.F S0 T.D T.Ws w).re))) (fun _ : Fin 1 => (0 : ℝ))) =
      T.F.realValue (Fin.append (Fin.append ord X) (fun _ : Fin 1 => (0 : ℝ))) *
        ((slowFactor T.F S0 w)⁻¹).re := by
    show (l3Value S0 T.F T.D T.Ws T.β T.Ψ (complexify _)).re = _
    rw [complexify_append, complexify_append, hstr]
    have hz0 : complexify (fun _ : Fin 1 => (0 : ℝ)) = fun _ : Fin 1 => (0 : ℂ) := by
      funext; simp [complexify]
    rw [hz0, T.value_straighten _ hord _ hXs (by rw [← hstr] at hY ⊢; exact hY) 0]
    have hFr : T.F.value (Fin.append (Fin.append (complexify ord) (complexify X))
        (fun _ : Fin 1 => (0 : ℂ))) =
        ((T.F.realValue (Fin.append (Fin.append ord X) (fun _ : Fin 1 => (0 : ℝ))) : ℝ) : ℂ) := by
      have h0 : (T.F.value (complexify (Fin.append (Fin.append ord X)
          (fun _ : Fin 1 => (0 : ℝ))))).im = 0 := T.F.real_values _ hFd
      have e : complexify (Fin.append (Fin.append ord X) (fun _ : Fin 1 => (0 : ℝ))) =
          Fin.append (Fin.append (complexify ord) (complexify X)) (fun _ : Fin 1 => (0 : ℂ)) := by
        rw [complexify_append, complexify_append, hz0]
      rw [← e]
      apply Complex.ext
      · rfl
      · exact h0
    rw [hFr, ← hwdef, hSr]
    simp [Complex.mul_re, Complex.inv_re]
  rw [hval]
  have hfun : (fun θ => (Complex.reCLM ((fun θ => (v θ : ℂ) + (T.D : ℂ) *
      straightPrim (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
        (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (v θ)) /
      straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
        (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (v θ))) θ))) =
      fun θ => v θ + (stateShift T.F S0 T.D T.Ws
        (slowCurve ord (slowRestrictR (S0 := S0) χ) T.D T.Ws (v θ))).re := by
    funext θ'
    simp [stateShift, Complex.add_re]
  rw [← hfun]
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, hcurve]
  rw [hSr, hbr]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.div_re,
    Complex.normSq_ofReal, Complex.inv_re]
  have hbne : (straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹) w).re ≠ 0 := by
    intro h; apply hb0 w hwU; rw [hbr, h]; simp
  obtain ⟨-, hSne, -⟩ := T.slow_facts w hwU
  have hSre : (slowFactor T.F S0 w).re ≠ 0 := by
    intro h; apply hSne; rw [hSr, h]; simp
  generalize (straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹) w).re = B at hbne ⊢
  generalize (slowFactor T.F S0 w).re = S at hSre ⊢
  field_simp
  simp

end L3Setup

#print axioms L3Setup.slowCurve_eq
#print axioms L3Setup.path_ode

end Hilbert16.TerminalAnnuli
