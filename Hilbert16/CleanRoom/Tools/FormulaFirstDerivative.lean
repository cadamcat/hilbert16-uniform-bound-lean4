import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.Root
/-! # The uniform first derivative of a positive formula

The finitely many independent first jets are bounded on an
ordinary ball along the actual free tail. Their sum bounds the
operator norm of the derivative at the selected independent inputs.
Source: `04-calculus.tex:197–205,356–402,561–605`,
`05-elimination.tex:264–281,452–474`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The sum of the coordinate column bounds is an operator norm
bound in the maximum norm. -/
theorem linear_norm_of_columns {N : ℕ} (f : Space N →L[ℝ] ℝ) (M : Fin N → ℝ)
    (pos : ∀ i, 0 ≤ M i) (bound : ∀ i, |f (Pi.single i 1)| ≤ M i) :
    ‖f‖ ≤ ∑ i, M i := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => pos i) ?_
  intro x
  have expansion : (∑ i, x i • (Pi.single i 1 : Space N)) = x := by
    classical
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne ne.symm]
    · simp
  have read : f x = ∑ i, x i * f (Pi.single i 1) := by
    calc
      f x = f (∑ i, x i • (Pi.single i 1 : Space N)) := congrArg f expansion.symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
  rw [read,Real.norm_eq_abs]
  calc
    |∑ i, x i * f (Pi.single i 1)| ≤ ∑ i, |x i * f (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (M i * ‖x‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,mul_comm]
      exact mul_le_mul (bound i) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) (abs_nonneg _) (pos i)
    _ = _ := (Finset.sum_mul ..).symm

namespace StageHistory

variable {T Tag : Type} {m n k M K N d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

/-- A positive scalar has a bounded first derivative at its actual
anchors in all independent coordinates. -/
theorem first_derivative_bounded (H : StageHistory source Y B)
    (f : PacketFormula (d+1) N M K) (ok : (H.packet f).isSome)
    (pos : ((H.packet f).get ok).Positive) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop, ‖fderiv ℝ (H.value f) (B.point a)‖ ≤ C := by
  have each (j : Fin (N+K)) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      |fderiv ℝ (H.value f) (B.point a) (Pi.single j 1)| ≤ K := by
    obtain ⟨r,L,hr,hL,room⟩ := H.jet_bounded f ok pos [j]
    refine ⟨L,hL,?_⟩
    filter_upwards [room,B.ordinary_converges.eventually (ball_mem_nhds _ hr)] with a ha ordinary
    have bound := ha _ ordinary
    have split : Fin.append (fun j => B.point a (Fin.castAdd K j))
        (fun j => B.point a (Fin.natAdd N j)) = B.point a := by
      funext j
      induction j using Fin.addCases <;> simp
    rw [split] at bound
    exact bound
  choose L positive bounds using each
  have nonneg : 0 ≤ ∑ j, L j := Finset.sum_nonneg fun j _ => (positive j).le
  refine ⟨(∑ j, L j)+1,by linarith,?_⟩
  filter_upwards [Filter.eventually_all.mpr bounds] with a ha
  exact (linear_norm_of_columns _ L (fun j => (positive j).le) ha).trans (le_add_of_nonneg_right zero_le_one)

#print axioms first_derivative_bounded

end StageHistory
end Hilbert16.CleanRoom
