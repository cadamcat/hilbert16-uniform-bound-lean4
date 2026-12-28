import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.RealBackstep
/-! # Two tests on one free path at one column

Two tests on the same free path whose real backgrounds are those of one chart along their real inputs, and whose ordinary
real references have the same jets at a column, have real backgrounds with the same jets there. The reference logarithms
and the rates at the column read the values and the first derivatives of the backgrounds only, so they agree as well.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57,663–709,795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The reference logarithms and the rates of two paths with the same free logarithms at a column depend on the values
and the first derivatives of the backgrounds there only. Source: `02-flags.tex:288–364`. -/
theorem FreePath.log_rate_eq_at (P Q : FreePath F) (free : P.freeLog = Q.freeLog) {u : ℝ} (pPast : P.start < u)
    (qPast : Q.start < u) (value : ∀ l, P.referenceBackground u l = Q.referenceBackground u l)
    (slope : ∀ l, deriv (fun v => P.referenceBackground v l) u = deriv (fun v => Q.referenceBackground v l) u)
    (i : Fin m) : P.referenceLog i u = Q.referenceLog i u ∧ P.rate i u = Q.rate i u := by
  have near : ∀ᶠ v in 𝓝 u, P.start < v ∧ Q.start < v :=
    (eventually_gt_nhds pPast).and (eventually_gt_nhds qPast)
  have each : ∀ d : ℕ, ∀ i : Fin m, m - i.val = d → P.referenceLog i u = Q.referenceLog i u ∧ P.rate i u = Q.rate i u := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd
      have later (j : Fin m) (lt : i < j) : P.referenceLog j u = Q.referenceLog j u ∧ P.rate j u = Q.rate j u :=
        ih (m - j.val) (by have := Fin.lt_def.mp lt; have := j.isLt; omega) j rfl
      by_cases freeI : i ∈ Set.range F.freeNode
      · obtain ⟨f, rfl⟩ := freeI
        have germ : P.referenceLog (F.freeNode f) =ᶠ[𝓝 u] Q.referenceLog (F.freeNode f) := by
          filter_upwards [near] with v ⟨hp, hq⟩
          rw [P.free_agreement f v hp, Q.free_agreement f v hq, free]
        exact ⟨germ.eq_of_nhds, germ.deriv_eq⟩
      · let form (L : Fin m → ℝ → ℝ) (B : ℝ → Space m) : ℝ → ℝ :=
          fun v => ∑ j, F.coefficient i j * Real.exp (L j v) + B v i
        have germP : P.referenceLog i =ᶠ[𝓝 u] form P.referenceLog P.referenceBackground := by
          filter_upwards [near] with v ⟨hp, _⟩
          exact P.dependent_agreement i v hp freeI
        have germQ : Q.referenceLog i =ᶠ[𝓝 u] form Q.referenceLog Q.referenceBackground := by
          filter_upwards [near] with v ⟨_, hq⟩
          exact Q.dependent_agreement i v hq freeI
        have derivative (L : Fin m → ℝ → ℝ) (B : ℝ → Space m) (smooth : ∀ j, DifferentiableAt ℝ (L j) u)
            (smoothB : DifferentiableAt ℝ (fun v => B v i) u) :
            HasDerivAt (form L B) (∑ j, F.coefficient i j * (Real.exp (L j u) * deriv (L j) u) +
              deriv (fun v => B v i) u) u := by
          have h := (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) =>
            ((smooth j).hasDerivAt.exp).const_mul (F.coefficient i j)).add smoothB.hasDerivAt
          convert h using 1
          funext v
          simp only [form, Pi.add_apply, Finset.sum_apply]
        have smoothP (j : Fin m) : DifferentiableAt ℝ (P.referenceLog j) u :=
          ((P.referenceLog_smooth j).differentiable (by simp)).differentiableAt
        have smoothQ (j : Fin m) : DifferentiableAt ℝ (Q.referenceLog j) u :=
          ((Q.referenceLog_smooth j).differentiable (by simp)).differentiableAt
        have smoothBP : DifferentiableAt ℝ (fun v => P.referenceBackground v i) u :=
          ((contDiff_pi.mp P.referenceBackground_smooth i).differentiable (by simp)).differentiableAt
        have smoothBQ : DifferentiableAt ℝ (fun v => Q.referenceBackground v i) u :=
          ((contDiff_pi.mp Q.referenceBackground_smooth i).differentiable (by simp)).differentiableAt
        have terms (j : Fin m) : F.coefficient i j * Real.exp (P.referenceLog j u) =
            F.coefficient i j * Real.exp (Q.referenceLog j u) := by
          by_cases lt : i < j
          · rw [(later j lt).1]
          · rw [F.triangular i j (not_lt.mp lt), zero_mul, zero_mul]
        have rates (j : Fin m) : F.coefficient i j * (Real.exp (P.referenceLog j u) * deriv (P.referenceLog j) u) =
            F.coefficient i j * (Real.exp (Q.referenceLog j u) * deriv (Q.referenceLog j) u) := by
          by_cases lt : i < j
          · have h := later j lt
            change F.coefficient i j * (Real.exp (P.referenceLog j u) * P.rate j u) =
              F.coefficient i j * (Real.exp (Q.referenceLog j u) * Q.rate j u)
            rw [h.1, h.2]
          · rw [F.triangular i j (not_lt.mp lt), zero_mul, zero_mul]
        refine ⟨?_, ?_⟩
        · rw [germP.eq_of_nhds, germQ.eq_of_nhds]
          change ∑ j, F.coefficient i j * Real.exp (P.referenceLog j u) + P.referenceBackground u i =
            ∑ j, F.coefficient i j * Real.exp (Q.referenceLog j u) + Q.referenceBackground u i
          rw [Finset.sum_congr rfl fun j _ => terms j, value i]
        · change deriv (P.referenceLog i) u = deriv (Q.referenceLog i) u
          rw [germP.deriv_eq, germQ.deriv_eq, (derivative _ _ smoothP smoothBP).deriv,
            (derivative _ _ smoothQ smoothBQ).deriv, Finset.sum_congr rfl fun j _ => rates j, slope i]
  exact each _ i rfl

variable {R S : PacketRequest m n k b}

/-- Two tests on one free path whose real backgrounds are those of a chart along their real inputs, with the same jets of
the ordinary real references at a column, have real backgrounds with the same jets there.
Source: `02-flags.tex:352–364`; `04-calculus.tex:663–709,795–812`. -/
theorem referenceBackground_jets_eq (C : PacketCore Tag F n b) (T : PacketTest F n b R) (U : PacketTest F n b S)
    (free : T.path.freeLog = U.path.freeLog) {u : ℝ} (pastT : T.workingAnchor - R.backstep < u)
    (pastU : U.workingAnchor - S.backstep < u)
    (readT : ∀ t, T.workingAnchor - R.backstep < t →
      T.path.referenceBackground t = C.realBackgroundFunction (packetRealSourcePath T t))
    (readU : ∀ t, U.workingAnchor - S.backstep < t →
      U.path.referenceBackground t = C.realBackgroundFunction (packetRealSourcePath U t))
    (inside : packetRealSourcePath U u ∈ C.realDomain) {r : ℕ}
    (jets : ∀ a ≤ r, ∀ j, realJet a (fun t => (T.ordinary.real_reference t j : ℂ)) u =
      realJet a (fun t => (U.ordinary.real_reference t j : ℂ)) u) :
    ∀ a ≤ r, ∀ l, realJet a (fun t => (T.path.referenceBackground t l : ℂ)) u =
      realJet a (fun t => (U.path.referenceBackground t l : ℂ)) u := by
  have first : (⟨0, T.path.smallestNode.pos⟩ : Fin m).val = 0 := rfl
  have curveT := realTestPath_analyticAt_backstep T ⟨0, T.path.smallestNode.pos⟩ first pastT
  have curveU := realTestPath_analyticAt_backstep U ⟨0, T.path.smallestNode.pos⟩ first pastU
  intro a ha l
  have germT : (fun t => (T.path.referenceBackground t l : ℂ)) =ᶠ[𝓝 u]
      fun t => (C.realBackgroundFunction (packetRealSourcePath T t) l : ℂ) := by
    filter_upwards [Ioi_mem_nhds pastT] with t past
    rw [readT t past]
  have germU : (fun t => (U.path.referenceBackground t l : ℂ)) =ᶠ[𝓝 u]
      fun t => (C.realBackgroundFunction (packetRealSourcePath U t) l : ℂ) := by
    filter_upwards [Ioi_mem_nhds pastU] with t past
    rw [readU t past]
  have jetOf {f g : ℝ → ℂ} (h : f =ᶠ[𝓝 u] g) : realJet a f u = realJet a g u := by
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    exact h.iteratedDeriv_eq a
  rw [jetOf germT, jetOf germU]
  have outer : ContDiffAt ℝ r (fun x : Space (n + k) => (C.realBackgroundFunction x l : ℂ)) (packetRealSourcePath U u) := by
    have h := (analyticAt_pi_iff.mp (C.realBackground_analytic _ inside) l).contDiffAt (n := r)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ h
  have coordinates : ∀ a ≤ r, ∀ j, realJet a (fun x => (packetRealSourcePath U x j : ℂ)) u =
      realJet a (fun x => (packetRealSourcePath T x j : ℂ)) u := by
    intro a ha j
    refine Fin.addCases (fun e => ?_) (fun e => ?_) j
    · simp only [packetRealSourcePath, Fin.append_left]
      exact (jets a ha e).symm
    · simp only [packetRealSourcePath, Fin.append_right, free]
  exact (realJet_comp_eq (g := fun x : Space (n + k) => (C.realBackgroundFunction x l : ℂ))
    curveU.contDiffAt curveT.contDiffAt outer coordinates a ha).symm

#print axioms FreePath.log_rate_eq_at
#print axioms referenceBackground_jets_eq

end Hilbert16.CleanRoom.JointGrowth
