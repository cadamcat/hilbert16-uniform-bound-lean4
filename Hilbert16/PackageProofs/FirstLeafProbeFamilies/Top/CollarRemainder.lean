import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarLower
import Hilbert16.Retest.PrefixSupport
/-!
# Scaled transition tails on the actual child collars

The fixed child budget is at least one above its exponent. After the
current multiplier is extracted, the original remainder therefore keeps
one full current scale. A common collar lower bound converts that scale
to a positive join precision on every member and both sides.
Source: 03-separation.tex:1089–1102,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Scaling the literal remainder by the chosen current exponent leaves
exactly the difference between the original budget and that exponent. -/
theorem probe_child_remainder_bound (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (a : ℝ)
    (sign : Bool) (ht : probeChildTransition (exponentCoordinates m ν) sign p a ∈ R.transitions)
    (hzero : [] ∈ R.derivatives) (i : ι) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign p).fringe)
    (hready : (A.test i).InWindow B.threshold z.re) :
    ‖Complex.exp ((a : ℂ) * ((A.test i).geometry.determination sign p).scale p z) *
        ((B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) ht).evaluation i).jet [] z‖ ≤
      B.constant * Real.exp (-(max a 0 + 1 - a) *
        (((A.test i).geometry.determination sign p).scale p z).re) := by
  have hbound := (B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) ht).estimate
    i [] hzero z ⟨hz, hready⟩
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  calc
    _ ≤ Real.exp (a * (((A.test i).geometry.determination sign p).scale p z).re) *
        (B.constant * Real.exp (-(max a 0 + 1) *
          (((A.test i).geometry.determination sign p).scale p z).re)) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 1
      congr 1
      ring

/-- One positive precision and one threshold control the scaled original
transition tail on all members and both collars. -/
theorem probe_child_collar_remainder_decay (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (a : ℝ)
    (ht : ∀ sign, probeChildTransition (exponentCoordinates m ν) sign p a ∈ R.transitions)
    (hzero : [] ∈ R.derivatives) (εlow : ℝ) (hεlow : 0 < εlow)
    (hlow : ∀ i, εlow ≤ (A.test i).geometry.epsilon p) :
    ∃ (c : ℝ), 0 < c ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign z, z ∈ ((A.test i).geometry.room sign p).collar →
        (A.test i).InWindow H z.re →
        ‖Complex.exp ((a : ℂ) * ((A.test i).geometry.determination sign p).scale p z) *
          ((B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) (ht sign)).evaluation i).jet [] z‖ ≤
          B.constant * Real.exp (-c * (A.test i).path.joinCost p z.re) := by
  obtain ⟨HL, hHL, hlower⟩ := probe_collar_scale_lower A
  let H : RateThreshold m := ⟨B.threshold.comparisons ++ HL.comparisons⟩
  refine ⟨εlow / 4, by positivity, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    · exact hHL e he
  · intro i sign z hz hready
    let x := (((A.test i).geometry.determination sign p).scale p z).re
    let J := (A.test i).path.joinCost p z.re
    have hJ : 0 < J := div_pos (Real.exp_pos _)
      ((A.test i).geometry.rates_positive sign p z.re hz.1.1)
    have hbase := hlower i sign p z hz
      (fun e he => hready.2 e (List.mem_append_right _ he))
    have hxlow : εlow / 4 * J ≤ x := by
      have hmul := mul_le_mul_of_nonneg_right (hlow i) hJ.le
      dsimp [x, J] at *
      linarith
    have hx : 0 ≤ x := (by positivity : 0 ≤ εlow / 4 * J).trans hxlow
    have hbudget : 1 ≤ max a 0 + 1 - a := by linarith [le_max_left a 0]
    have hnegative : -(max a 0 + 1 - a) * x ≤ -(εlow / 4) * J := by
      have hmul := mul_le_mul_of_nonneg_right hbudget hx
      linarith
    exact (probe_child_remainder_bound B ν p a sign (ht sign) hzero i z
      (probe_collar_subset_fringe (A.test i).geometry sign p hz)
      ⟨hready.1, fun e he => hready.2 e (List.mem_append_left _ he)⟩).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnegative) B.constant_positive.le)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
