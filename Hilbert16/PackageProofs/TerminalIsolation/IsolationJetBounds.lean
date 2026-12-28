import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.ChildGapBounds
import Hilbert16.PackageProofs.TerminalIsolation.JetExponential
import Hilbert16.PackageProofs.TerminalIsolation.JetProducts
import Hilbert16.PackageProofs.TerminalIsolation.JetSums
import Hilbert16.PackageProofs.TerminalIsolation.LocalTransition
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.PackageProofs.TerminalIsolation.ScaledTransitionBounds
import Hilbert16.PackageProofs.TerminalIsolation.TransitionFormula
import Hilbert16.PackageProofs.TerminalIsolation.TransitionReadingSmooth
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.Retest.FormalArray
/-!
# The normalized terminal isolation estimate

The scaled tail and finite child gap sum use one actual transition budget,
truncation and local atom reading. Their positive precisions and left edges
are combined only after both estimates have been obtained.
Source: 03-separation.tex:1065–1116,1226–1238; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem exists_terminal_isolation_jet_bound {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (sign : Bool) (a budget : ℝ)
    (hab : a < budget) (last : p.val + 1 = m) (lastFree : Fin k) (hlast : F.freeNode lastFree = p)
    (hrequest : (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
      G.request.transitions)
    (K : Set (ComplexSpace n)) (J : Finset ℝ) (B gap : ℝ)
    (hroomK : G.request.ordinary.larger ⊆ K)
    (hJ : ∀ c, c ∈ J ↔ c = a ∨
      c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧ c < max 0 budget + 1)
    (hdomains : ∀ c ∈ J, K ⊆ (C.coefficient sign (Function.update ell p c)).domain)
    (hB : 0 ≤ B)
    (hbound : ∀ c ∈ J, ∀ word ∈ G.request.derivatives, ∀ x : ComplexSpace (n + k),
      terminalOrdinaryProjection x ∈ K →
      ‖complexIndependentJet word
        (fun y => (C.coefficient sign (Function.update ell p c)).value
          (terminalOrdinaryProjection y)) x‖ ≤ B)
    (hgap : 0 < gap) (hgapChild : ∀ c ∈ J, a < c → gap ≤ c - a)
    (hearlier : ∀ c, c ∈ earlierChildSet C p ell a → ∀ t,
      t ∈ G.request.ordinary.larger →
      (C.coefficient sign (Function.update ell p c)).value t = 0)
    {Ω : Set ℂ}
    (S : FormulaEvaluation (G.evaluation ()) (childIsolationFormula C sign p ell a) Ω)
    (hcollar : Ω ⊆ (G.test.geometry.room sign p).collar) :
    ∃ constant precision left : ℝ, 0 < constant ∧ 0 < precision ∧
      G.test.path.start < left ∧
      ∀ z, z ∈ Ω → left < z.re → ∀ word ∈ G.request.derivatives,
        ‖S.jet word z‖ ≤ constant * Real.exp (-precision * G.test.path.joinCost p z.re) := by
  classical
  obtain ⟨CT, cT, lT, hCT, hcT, hlT, htail⟩ :=
    exists_scaled_transition_jet_bound G sign a budget lastFree hlast hab hrequest
  obtain ⟨CC, cC, lC, hCC, hcC, hlC, hchild⟩ :=
    exists_terminal_child_gap_jet_bound G sign a budget last lastFree hlast hrequest
      K J B gap hroomK hJ hdomains hB hbound hgap hgapChild hearlier
  let precision := min cT cC
  obtain ⟨floor, hfloor⟩ := eventually_atTop.mp
    ((Hilbert16.PackageProofs.WeightedMaximum.eventually_ready_coupledFarThreshold
      G.control.far ()).and (eventually_ge_atTop (G.test.workingAnchor - G.request.backstep)))
  let left := max (max lT lC) floor
  have hprecision : 0 < precision := lt_min hcT hcC
  have hleft : G.test.path.start < left := hlT.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨CT+CC, precision, left, add_pos hCT hCC, hprecision, hleft, ?_⟩
  intro z hz hzleft word hword
  have hzold := hcollar hz
  have hzfringe := terminalRoom_collar_subset_fringe (G.test.geometry.room sign p) hzold
  have hlTz : lT < z.re := (le_max_left lT lC).trans_lt ((le_max_left _ _).trans_lt hzleft)
  have hlCz : lC < z.re := (le_max_right lT lC).trans_lt ((le_max_left _ _).trans_lt hzleft)
  obtain ⟨hr, hw⟩ := hfloor z.re ((le_max_right _ _).trans hzleft.le)
  have hpacket := G.control.far.packet_ready () z.re hr
  let Tr := G.coupled.bounds.transition
    (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) hrequest
  obtain ⟨W, v, hW, hxW, hsmooth, hTr, hatom, hIso⟩ :=
    terminalIsolation_local_scaled_transition sign p ell a budget lastFree hlast
      Tr.truncation hab S (Tr.evaluation ()) hz ⟨hzfringe, hw, hpacket⟩ hzold.1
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
  have ht : ‖complexIndependentJet word f (G.test.input z)‖ ≤
      CT * Real.exp (-cT * G.test.path.joinCost p z.re) :=
    htail z hzold hlTz W _ hW hxW htransition (fun q _ => (hTr q).symm) word hword
  have hc : ‖complexIndependentJet word g (G.test.input z)‖ ≤
      CC * Real.exp (-cC * G.test.path.joinCost p z.re) :=
    hchild z hzold hlCz W v hW hxW hsmooth hatom word hword
  have hjoin : 0 ≤ G.test.path.joinCost p z.re := by
    change 0 ≤ Real.exp (G.test.path.referenceLog p z.re) / G.test.path.rate p z.re
    exact div_nonneg (Real.exp_pos _).le (G.test.geometry.rates_positive sign p z.re hzold.1.1).le
  have hdecay (c : ℝ) (hc : precision ≤ c) :
      Real.exp (-c * G.test.path.joinCost p z.re) ≤
        Real.exp (-precision * G.test.path.joinCost p z.re) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hjoin)
  rw [hIso word]
  change ‖complexIndependentJet word (fun x => f x + g x) (G.test.input z)‖ ≤ _
  rw [terminalIndependentJet_add hW hf hg word hxW]
  calc
    _ ≤ ‖complexIndependentJet word f (G.test.input z)‖ +
        ‖complexIndependentJet word g (G.test.input z)‖ := norm_add_le _ _
    _ ≤ CT * Real.exp (-cT * G.test.path.joinCost p z.re) +
        CC * Real.exp (-cC * G.test.path.joinCost p z.re) := add_le_add ht hc
    _ ≤ CT * Real.exp (-precision * G.test.path.joinCost p z.re) +
        CC * Real.exp (-precision * G.test.path.joinCost p z.re) :=
      add_le_add (mul_le_mul_of_nonneg_left (hdecay cT (min_le_left _ _)) hCT.le)
        (mul_le_mul_of_nonneg_left (hdecay cC (min_le_right _ _)) hCC.le)
    _ = _ := by ring

end Hilbert16.PackageProofs.TerminalIsolation
