import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthDefect
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketDesign.DerivativeCore
/-! # Path defects and discarded free inputs -/

noncomputable section

namespace Hilbert16.OneRateLayers.StableWeightedDefect

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped Topology

/-- Every independent jet has zero defect in a discarded free input. -/
theorem jet_free_defect_zero {Tag : Type} {n k : ℕ}
    (g : LiftedFunction Tag (n + k)) (node : Fin k → ℕ) (depth : ℕ)
    (h : g.IndependentBefore node depth) (r : g.Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k))
    (hx : x ∈ g.domain r) (l : Fin k) (hl : node l < depth) :
    inputDefect (Fin.natAdd n l) (complexIndependentJet word (g.value r)) x = 0 := by
  let G := complexIndependentJet word (g.value r)
  have hG : DifferentiableAt ℝ G x :=
    ((independentJet_smooth (g.domain_open r) (g.smooth r) word).contDiffAt
      ((g.domain_open r).mem_nhds hx)).differentiableAt (by simp)
  have hinv := Hilbert16.PacketDesign.complexIndependentJet_invariant (g.domain_open r) (g.smooth r)
    node depth (fun x y hx hy ho hf => h r x y hx hy ho hf) word
  have hd (v : ℂ) : fderiv ℝ G x (Pi.single (Fin.natAdd n l) v) = 0 := by
    let w : ComplexSpace (n + k) := Pi.single (Fin.natAdd n l) v
    have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hcomp := hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hcont : Continuous (fun t : ℝ => x + t • w) := by fun_prop
    have hev : ∀ᶠ t : ℝ in nhds 0, x + t • w ∈ g.domain r :=
      (hcont.tendsto 0).eventually (by simpa using (g.domain_open r).mem_nhds hx)
    have heq : (fun t : ℝ => G (x + t • w)) =ᶠ[nhds 0] fun _ => G x := by
      filter_upwards [hev] with t ht
      apply hinv (x + t • w) x ht hx
      · intro q
        have hne : (Fin.castAdd k q) ≠ (Fin.natAdd n l) := by
          intro hq
          have hv := congrArg Fin.val hq
          simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hv
          omega
        simp [w, Pi.single_apply, hne, Ne.symm hne]
      · intro q hq
        have hql : q ≠ l := by intro he; subst q; omega
        simp [w, hql, Fin.natAdd_inj]
    rw [← hcomp.deriv]
    change deriv (fun t : ℝ => G (x + t • w)) 0 = 0
    rw [heq.deriv_eq]
    exact deriv_const _ _
  dsimp [inputDefect, complexIndependentJet]
  rw [hd Complex.I, hd 1]
  simp

/-- The path chain rule needs derivative bounds only for retained inputs. -/
theorem path_bound {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (g : LiftedFunction Tag (n + k)) (D : Set ℂ) (hD : IsOpen D)
    (V : LiftedEvaluation g D T.input) (j : Fin m)
    (hind : g.IndependentBefore (fun l => (F.freeNode l).val) j.val)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) (hz : z ∈ D)
    (hu : DifferentiableAt ℂ T.input z) (Kd c₀ c₁ Z : ℝ) (hKd : 0 ≤ Kd)
    (hdef : ∀ t : Fin (n + k), ‖liftedDefect V word (.independent t) z‖ ≤ Kd * Real.exp (-(c₁ * Z)))
    (ho : ∀ t : Fin n, ‖deriv T.input z (Fin.castAdd k t)‖ ≤ Real.exp ((c₁ - c₀) * Z))
    (hf : ∀ l : Fin k, j ≤ F.freeNode l →
      ‖deriv T.input z (Fin.natAdd n l)‖ ≤ Real.exp ((c₁ - c₀) * Z)) :
    ‖liftedDefect V word .path z‖ ≤ (n + k : ℝ) * Kd * Real.exp (-(c₀ * Z)) := by
  obtain ⟨W, r, hW, hzW, _, hloc⟩ := V.locally_represented z hz
  have hzU : z ∈ W ∩ D := ⟨hzW, hz⟩
  let G := complexIndependentJet word (g.value r)
  have hx : T.input z ∈ g.domain r := (hloc z hzU).1
  have hG : DifferentiableAt ℝ G (T.input z) :=
    ((independentJet_smooth (g.domain_open r) (g.smooth r) word).contDiffAt
      ((g.domain_open r).mem_nhds hx)).differentiableAt (by simp)
  have heq : V.jet word =ᶠ[nhds z] G ∘ T.input := by
    filter_upwards [(hW.inter hD).mem_nhds hzU] with w hw
    exact (hloc w hw).2 word
  have hdf (t : Fin (n + k)) : inputDefect t G (T.input z) = liftedDefect V word (.independent t) z := by
    dsimp [inputDefect, liftedDefect, complexIndependentJet]
    rw [(hloc z hzU).2 ((t, true) :: word), (hloc z hzU).2 ((t, false) :: word)]
    rfl
  change ‖fderiv ℝ (V.jet word) z Complex.I - Complex.I * fderiv ℝ (V.jet word) z 1‖ ≤ _
  rw [heq.fderiv_eq, path_defect_eq_sum_conj hG hu]
  have hexp : Kd * Real.exp (-(c₁ * Z)) * Real.exp ((c₁ - c₀) * Z) = Kd * Real.exp (-(c₀ * Z)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    ring
  have hbound (t : Fin (n + k)) (hd : ‖deriv T.input z t‖ ≤ Real.exp ((c₁ - c₀) * Z)) :
      ‖inputDefect t G (T.input z) * star (deriv T.input z t)‖ ≤ Kd * Real.exp (-(c₀ * Z)) := by
    rw [norm_mul, norm_star]
    calc _ ≤ (Kd * Real.exp (-(c₁ * Z))) * Real.exp ((c₁ - c₀) * Z) :=
        mul_le_mul (by rw [hdf]; exact hdef t) hd (norm_nonneg _) (by positivity)
      _ = Kd * Real.exp (-(c₀ * Z)) := hexp

  have hterm (t : Fin (n + k)) :
      ‖inputDefect t G (T.input z) * star (deriv T.input z t)‖ ≤ Kd * Real.exp (-(c₀ * Z)) := by
    refine Fin.addCases (fun q => hbound _ (ho q)) (fun l => ?_) t
    by_cases hl : j ≤ F.freeNode l
    · exact hbound _ (hf l hl)
    · have hzero := jet_free_defect_zero g (fun l => (F.freeNode l).val) j.val hind r word (T.input z) hx l
        (Fin.lt_def.mp (lt_of_not_ge hl))
      rw [hzero]
      simp only [zero_mul, norm_zero]
      positivity
  calc _ ≤ ∑ t : Fin (n + k), ‖inputDefect t G (T.input z) * star (deriv T.input z t)‖ := norm_sum_le _ _
    _ ≤ ∑ _t : Fin (n + k), Kd * Real.exp (-(c₀ * Z)) := Finset.sum_le_sum fun t _ => hterm t
    _ = (n + k : ℝ) * Kd * Real.exp (-(c₀ * Z)) := by simp [nsmul_eq_mul, Nat.cast_add]; ring

end Hilbert16.OneRateLayers.StableWeightedDefect
