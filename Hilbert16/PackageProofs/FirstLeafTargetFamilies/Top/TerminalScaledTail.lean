import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.JetNormBounds
import Hilbert16.PackageProofs.TerminalIsolation.ScaledTransitionBounds
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
/-!
# Common scaled terminal transition tails

The actual differentiated transition bounds and a prescribed common collar
margin give one tail constant and precision before every test and reading.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem leaf_terminal_scaled_tail {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {p : Fin m} {ell : Space m} (sign : Bool) (a budget : ℝ)
    (lastFree : Fin k) (hlast : F.freeNode lastFree = p) (hab : a < budget)
    (hrequest : (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
      R.transitions) (margin : ℝ) (hmargin : 0 < margin) :
    ∃ constant precision : ℝ, 0 < constant ∧ 0 < precision ∧
      ∀ i z, z ∈ ((A.test i).geometry.room sign p).collar →
      (A.test i).InWindow B.threshold z.re →
      margin * (A.test i).path.joinCost p z.re ≤
        (((A.test i).geometry.determination sign p).scale p z).re →
      ∀ (W : Set (ComplexSpace (n + k))) (f : ComplexSpace (n + k) → ℂ),
      IsOpen W → (A.test i).input z ∈ W → ContDiffOn ℝ (⊤ : ℕ∞) f W →
      (∀ q ∈ R.derivatives, complexIndependentJet q f ((A.test i).input z) =
        ((B.transition
          (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m)
          hrequest).evaluation i).jet q z) →
      ∀ word ∈ R.derivatives,
        ‖complexIndependentJet word
          (fun x => Complex.exp ((a : ℂ) * x (Fin.natAdd n lastFree)) * f x)
          ((A.test i).input z)‖ ≤
          constant * Real.exp (-precision * (A.test i).path.joinCost p z.re) := by
  classical
  let precision := (budget - a) * margin
  have hprecision : 0 < precision := mul_pos (sub_pos.mpr hab) hmargin
  let weight := fun w : List (ComplexDerivativeSlot (n + k)) =>
    (2 : ℝ) ^ w.length * max 1 |a| ^ w.length
  have hweight : ∀ w, 0 ≤ weight w := fun w => mul_nonneg
    (pow_nonneg (by norm_num) _) (pow_nonneg (le_trans (by norm_num) (le_max_left 1 |a|)) _)
  let total := ∑ w ∈ R.derivatives, weight w
  have htotal : 0 ≤ total := Finset.sum_nonneg fun w _ => hweight w
  let constant := (1 + total) * B.constant
  have hconstant : 0 < constant :=
    mul_pos (by linarith) B.constant_positive
  refine ⟨constant, precision, hconstant, hprecision, ?_⟩
  intro i z hz hreadyBounds hRe W f hW hxW hf hjet word hword
  let Tr := B.transition
    (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) hrequest
  let Z := ((A.test i).geometry.determination sign p).scale p z
  have hzfringe := terminalRoom_collar_subset_fringe ((A.test i).geometry.room sign p) hz
  have hcoord : ((A.test i).input z) (Fin.natAdd n lastFree) = Z := by
    dsimp only [Z]
    rw [terminal_scale_eq_free (A.test i).geometry hlast sign p hz.1]
    simp [PacketTest.input]
  have hsub : ∀ q, q.Sublist word → ‖complexIndependentJet q f ((A.test i).input z)‖ ≤
      B.constant * Real.exp (-budget * Z.re) := by
    intro q hq
    rw [hjet q (R.derivatives_sublist word hword q hq)]
    exact Tr.estimate i q (R.derivatives_sublist word hword q hq) z ⟨hzfringe, hreadyBounds⟩
  have hscaled := terminalExpMul_jet_norm_le (Fin.natAdd n lastFree) a hW hf word hxW hsub
  have hweightLe : weight word ≤ 1 + total := by
    have hs := Finset.single_le_sum (f := weight) (fun w _ => hweight w) hword
    exact hs.trans (by dsimp [total]; linarith)
  have hprefactor : weight word * B.constant ≤ constant :=
    mul_le_mul_of_nonneg_right hweightLe B.constant_positive.le
  have hdecay : Real.exp (a * Z.re) * Real.exp (-budget * Z.re) ≤
      Real.exp (-precision * (A.test i).path.joinCost p z.re) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hneg := mul_le_mul_of_nonpos_left hRe (show a - budget ≤ 0 by linarith [hab])
    dsimp [precision]
    nlinarith [hneg]
  calc
    _ ≤ weight word * (B.constant * Real.exp (-budget * Z.re)) *
        Real.exp (a * Z.re) := by simpa only [hcoord] using hscaled
    _ = (weight word * B.constant) *
        (Real.exp (a * Z.re) * Real.exp (-budget * Z.re)) := by ring
    _ ≤ constant * (Real.exp (a * Z.re) * Real.exp (-budget * Z.re)) :=
      mul_le_mul_of_nonneg_right hprefactor (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ ≤ constant * Real.exp (-precision * (A.test i).path.joinCost p z.re) :=
      mul_le_mul_of_nonneg_left hdecay hconstant.le


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
