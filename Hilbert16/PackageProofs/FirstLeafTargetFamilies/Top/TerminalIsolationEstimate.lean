import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalChildGaps
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalScaledTail
import Hilbert16.PackageProofs.TerminalIsolation.IsolationJetBounds
import Hilbert16.PackageProofs.TerminalIsolation.JetExponential
import Hilbert16.PackageProofs.TerminalIsolation.JetProducts
import Hilbert16.PackageProofs.TerminalIsolation.JetSums
import Hilbert16.PackageProofs.TerminalIsolation.LocalTransition
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.PackageProofs.TerminalIsolation.ScaledTransitionBounds
import Hilbert16.PackageProofs.TerminalIsolation.TransitionFormula
import Hilbert16.PackageProofs.TerminalIsolation.TransitionReadingSmooth
import Hilbert16.Retest.FormalArray
/-!
# Uniform terminal isolation in independent derivatives

The same actual transition reading combines the common scaled tail with
all finite child gaps before any member, collar point or derivative varies.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem leaf_terminal_isolation_estimate {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Bounds : DifferentiatedPacketBounds A E) {p : Fin m} {ell : Space m} (sign : Bool) (a budget : ℝ)
    (hab : a < budget) (last : p.val + 1 = m) (lastFree : Fin k) (hlast : F.freeNode lastFree = p)
    (hrequest : (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
      R.transitions)
    (K : Set (ComplexSpace n)) (J : Finset ℝ) (B gap : ℝ)
    (hroomK : R.ordinary.larger ⊆ K)
    (hJ : ∀ c, c ∈ J ↔ c = a ∨
      c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧ c < max 0 budget + 1)
    (hdomains : ∀ c ∈ J, K ⊆ (C.coefficient sign (Function.update ell p c)).domain)
    (hB : 0 ≤ B)
    (hbound : ∀ c ∈ J, ∀ word ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      terminalOrdinaryProjection x ∈ K →
      ‖complexIndependentJet word
        (fun y => (C.coefficient sign (Function.update ell p c)).value
          (terminalOrdinaryProjection y)) x‖ ≤ B)
    (hgap : 0 < gap) (hgapChild : ∀ c ∈ J, a < c → gap ≤ c - a)
    (hearlier : ∀ c, c ∈ earlierChildSet C p ell a → ∀ t,
      t ∈ R.ordinary.larger →
      (C.coefficient sign (Function.update ell p c)).value t = 0)
    (margin : ℝ) (hmargin : 0 < margin) :
    ∃ constant precision : ℝ, 0 < constant ∧ 0 < precision ∧
      ∀ i (S : FormulaEvaluation (E i) (childIsolationFormula C sign p ell a)
        ((A.test i).admittedRegion Bounds.threshold sign p .collar)) z,
        z ∈ ((A.test i).geometry.room sign p).collar →
        (A.test i).InWindow Bounds.threshold z.re →
        margin * (A.test i).path.joinCost p z.re ≤
          (((A.test i).geometry.determination sign p).scale p z).re →
        ∀ word ∈ R.derivatives,
          ‖S.jet word z‖ ≤ constant * Real.exp (-precision * (A.test i).path.joinCost p z.re) := by
  classical
  obtain ⟨CT, cT, hCT, hcT, htail⟩ :=
    leaf_terminal_scaled_tail Bounds sign a budget lastFree hlast hab hrequest margin hmargin
  obtain ⟨CC, cC, hCC, hcC, hchild⟩ :=
    leaf_terminal_child_gaps Bounds sign a budget last lastFree hlast hrequest
      K J B gap hroomK hJ hdomains hB hbound hgap hgapChild hearlier margin hmargin
  let precision := min cT cC
  have hprecision : 0 < precision := lt_min hcT hcC
  refine ⟨CT+CC, precision, add_pos hCT hCC, hprecision, ?_⟩
  intro i S z hz hready hRe word hword
  have hzold := hz
  have hzfringe := terminalRoom_collar_subset_fringe ((A.test i).geometry.room sign p) hzold
  let Tr := Bounds.transition
    (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) hrequest
  obtain ⟨W, v, hW, hxW, hsmooth, hTr, hatom, hIso⟩ :=
    terminalIsolation_local_scaled_transition sign p ell a budget lastFree hlast
      Tr.truncation hab S (Tr.evaluation i) ⟨hz, hready⟩ ⟨hzfringe, hready⟩ hzold.1
  let f := fun x => Complex.exp ((a : ℂ) * x (Fin.natAdd n lastFree)) *
    (PacketFormula.transition sign p (prefixCoefficients ell p)
      Tr.truncation.terms.toList).eval v x
  let remTerms := Tr.truncation.terms.toList.filter (· ≠ a)
  let gapFun := fun (c : ℝ) (x : ComplexSpace (n + k)) =>
    Complex.exp (((a-c : ℝ) : ℂ) * x (Fin.natAdd n lastFree)) *
      v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)) x
  let g := fun x => (remTerms.map fun c => gapFun c x).sum
  have htransition := terminalTransition_reading_smooth sign p ell
    Tr.truncation.terms.toList v W hsmooth
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f W :=
    (terminalExpCoord_contDiff (Fin.natAdd n lastFree) (a : ℂ)).contDiffOn.mul htransition
  have hgapSmooth : ∀ c ∈ remTerms, ContDiffOn ℝ (⊤ : ℕ∞) (gapFun c) W := by
    intro c hc
    exact (terminalExpCoord_contDiff (Fin.natAdd n lastFree) ((a-c : ℝ) : ℂ)).contDiffOn.mul
      (hsmooth _ (terminalTransition_child_atom_mem (C := C) sign p
        (prefixCoefficients ell p) Tr.truncation.terms.toList (List.mem_filter.mp hc).1))
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g W := terminalSmooth_listSum remTerms gapFun W hgapSmooth
  have ht : ‖complexIndependentJet word f ((A.test i).input z)‖ ≤
      CT * Real.exp (-cT * (A.test i).path.joinCost p z.re) :=
    htail i z hzold hready hRe W _ hW hxW htransition (fun q _ => (hTr q).symm) word hword
  have hc : ‖complexIndependentJet word g ((A.test i).input z)‖ ≤
      CC * Real.exp (-cC * (A.test i).path.joinCost p z.re) :=
    hchild i z hzold hready hRe W v hW hxW hsmooth hatom word hword
  have hjoin : 0 ≤ (A.test i).path.joinCost p z.re := by
    change 0 ≤ Real.exp ((A.test i).path.referenceLog p z.re) / (A.test i).path.rate p z.re
    exact div_nonneg (Real.exp_pos _).le ((A.test i).geometry.rates_positive sign p z.re hzold.1.1).le
  have hdecay (c : ℝ) (hc : precision ≤ c) :
      Real.exp (-c * (A.test i).path.joinCost p z.re) ≤
        Real.exp (-precision * (A.test i).path.joinCost p z.re) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hjoin)
  rw [hIso word]
  change ‖complexIndependentJet word (fun x => f x + g x) ((A.test i).input z)‖ ≤ _
  rw [terminalIndependentJet_add hW hf hg word hxW]
  calc
    _ ≤ ‖complexIndependentJet word f ((A.test i).input z)‖ +
        ‖complexIndependentJet word g ((A.test i).input z)‖ := norm_add_le _ _
    _ ≤ CT * Real.exp (-cT * (A.test i).path.joinCost p z.re) +
        CC * Real.exp (-cC * (A.test i).path.joinCost p z.re) := add_le_add ht hc
    _ ≤ CT * Real.exp (-precision * (A.test i).path.joinCost p z.re) +
        CC * Real.exp (-precision * (A.test i).path.joinCost p z.re) :=
      add_le_add (mul_le_mul_of_nonneg_left (hdecay cT (min_le_left _ _)) hCT.le)
        (mul_le_mul_of_nonneg_left (hdecay cC (min_le_right _ _)) hCC.le)
    _ = _ := by ring


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
