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
import Hilbert16.PackageProofs.TerminalIsolation.EventualScaleLower
import Hilbert16.PackageProofs.TerminalIsolation.JetExponential
import Hilbert16.PackageProofs.TerminalIsolation.JetNormBounds
import Hilbert16.PackageProofs.TerminalIsolation.JetSums
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.PackageProofs.TerminalIsolation.ScaledTransitionBounds
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
import Hilbert16.PackageProofs.TerminalIsolation.TerminalRawJets
import Hilbert16.PackageProofs.TerminalIsolation.TransitionFormula
import Hilbert16.PackageProofs.TerminalIsolation.VanishingJets
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.Retest.FormalArray
/-!
# Exponential bounds for the actual finite child gap sum

The retained compact ordinary room bounds the finite requested jets. Earlier
children have zero jets on that room, while later children have a common
positive finite gap. Constants precede every collar point and local reading.
Source: 03-separation.tex:1065–1116,1226–1238; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem exists_terminal_child_gap_jet_bound {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (sign : Bool) (a budget : ℝ)
    (last : p.val + 1 = m) (lastFree : Fin k) (hlast : F.freeNode lastFree = p)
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
      (C.coefficient sign (Function.update ell p c)).value t = 0) :
    ∃ constant precision left : ℝ, 0 < constant ∧ 0 < precision ∧
      G.test.path.start < left ∧
      let Tr := G.coupled.bounds.transition
        (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) hrequest
      ∀ z, z ∈ (G.test.geometry.room sign p).collar → left < z.re →
      ∀ (W : Set (ComplexSpace (n + k)))
        (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
        IsOpen W → G.test.input z ∈ W →
        (∀ atom ∈ (PacketFormula.transition sign p (prefixCoefficients ell p)
            Tr.truncation.terms.toList).atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v atom) W) →
        (∀ atom ∈ (PacketFormula.transition sign p (prefixCoefficients ell p)
            Tr.truncation.terms.toList).atoms, ∀ word,
          complexIndependentJet word (v atom) (G.test.input z) =
            (atom.evaluation (G.evaluation ())).jet word z) →
        ∀ word ∈ G.request.derivatives,
          ‖complexIndependentJet word
            (fun x => ((Tr.truncation.terms.toList.filter (· ≠ a)).map fun (c : ℝ) =>
              Complex.exp (((a - c : ℝ) : ℂ) * x (Fin.natAdd n lastFree)) *
                v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)) x).sum)
            (G.test.input z)‖ ≤
            constant * Real.exp (-precision * G.test.path.joinCost p z.re) := by
  classical
  obtain ⟨margin, left, hmargin, hleft, hscale⟩ := exists_terminal_collar_scale_lower G sign
  let weight := fun (c : ℝ) (w : List (ComplexDerivativeSlot (n + k))) =>
    (2 : ℝ) ^ w.length * max 1 |a - c| ^ w.length
  have hweight : ∀ c w, 0 ≤ weight c w := fun c w => mul_nonneg
    (pow_nonneg (by norm_num) _) (pow_nonneg (le_trans (by norm_num) (le_max_left 1 |a-c|)) _)
  let total := ∑ c ∈ J, ∑ w ∈ G.request.derivatives, weight c w
  have htotal : 0 ≤ total := Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun w _ => hweight c w
  let constant := (J.card + 1 : ℝ) * (1 + total) * (B + 1)
  have hconstant : 0 < constant := by
    dsimp [constant]
    positivity
  let precision := gap * margin
  have hprecision : 0 < precision := mul_pos hgap hmargin
  obtain ⟨start, hstart⟩ := eventually_atTop.mp
    ((Hilbert16.PackageProofs.WeightedMaximum.eventually_ready_coupledFarThreshold
      G.control.far ()).and (eventually_ge_atTop (G.test.workingAnchor - G.request.backstep)))
  refine ⟨constant, precision, max left start, hconstant, hprecision,
    hleft.trans_le (le_max_left _ _), ?_⟩
  dsimp only
  let Tr := G.coupled.bounds.transition
    (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) hrequest
  let terms := Tr.truncation.terms.toList
  let remTerms := terms.filter (· ≠ a)
  intro z hz hzleft W v hW hxW hsmooth hatom word hword
  let Z := (G.test.geometry.determination sign p).scale p z
  obtain ⟨hjoin, hRe⟩ := hscale z hz (lt_of_le_of_lt (le_max_left _ _) hzleft)
  have hcoord : (G.test.input z) (Fin.natAdd n lastFree) = Z := by
    dsimp only [Z]
    rw [terminal_scale_eq_free G.test.geometry hlast sign p hz.1]
    simp [PacketTest.input]
  have hchildData (c : ℝ) (hc : c ∈ terms) :
      c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧ c ∈ J := by
    have hcFin : c ∈ Tr.truncation.terms := Finset.mem_toList.mp hc
    have hchild := ((Tr.truncation.exact_terms c).mp hcFin).1
    have hceiling := Tr.truncation_terms c hcFin
    exact ⟨hchild, (hJ c).mpr (Or.inr ⟨hchild, hceiling⟩)⟩
  have hinputLarger : terminalOrdinaryProjection (G.test.input z) ∈
      G.request.ordinary.larger := by
    have hproj : terminalOrdinaryProjection (G.test.input z) = G.test.ordinary.value z := by
      rw [terminalOrdinaryProjection_coordinates]
      funext j
      simp [PacketTest.input]
    rw [hproj]
    exact (G.test.room_ordinary_range hz.1).2
  have hzfringe := terminalRoom_collar_subset_fringe (G.test.geometry.room sign p) hz
  obtain ⟨hfar, hw⟩ := hstart z.re ((le_max_right _ _).trans hzleft.le)
  have hpacket := G.control.far.packet_ready () z.re hfar
  have hchildJet (c : ℝ) (hc : c ∈ terms) (q : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet q
        (v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c))) (G.test.input z) =
        complexIndependentJet q
          (fun y => (C.coefficient sign (Function.update ell p c)).value
            (terminalOrdinaryProjection y)) (G.test.input z) := by
    have ha := terminalTransition_child_atom_mem (C := C) sign p
      (prefixCoefficients ell p) terms hc
    rw [hatom _ ha q]
    exact terminalRawJet_eq_coefficientJet G sign c last hz.1
      ((Tr.evaluation ()).atom_domains _ ha ⟨hzfringe, hw, hpacket⟩)
      (hroomK.trans (hdomains c (hchildData c hc).2)) q
  have hchildZero (c : ℝ) (hc : c ∈ terms) (hca : c < a)
      (q : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet q
        (v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c))) (G.test.input z) = 0 := by
    rw [hchildJet c hc q]
    have hEarlier : c ∈ earlierChildSet C p ell a := by
      change (c ∈ C.tree.children true p (prefixCoefficients ell p) ∨
        c ∈ C.tree.children false p (prefixCoefficients ell p)) ∧ c < a
      cases sign with
      | false => exact ⟨Or.inr (hchildData c hc).1, hca⟩
      | true => exact ⟨Or.inl (hchildData c hc).1, hca⟩
    exact terminalIndependentJet_eq_zero_of_eqOn
      (G.request.ordinary.larger_open.preimage
        (terminalOrdinaryProjectionRCLM n k).continuous)
      (fun y hy => hearlier c hEarlier (terminalOrdinaryProjection y) hy) q hinputLarger
  let gapFun := fun (c : ℝ) (x : ComplexSpace (n + k)) =>
    Complex.exp (((a - c : ℝ) : ℂ) * x (Fin.natAdd n lastFree)) *
      v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)) x
  have hgapSmooth : ∀ c ∈ remTerms, ContDiffOn ℝ (⊤ : ℕ∞) (gapFun c) W := by
    intro c hc
    exact (terminalExpCoord_contDiff (Fin.natAdd n lastFree) ((a-c : ℝ) : ℂ)).contDiffOn.mul
      (hsmooth _ (terminalTransition_child_atom_mem (C := C) sign p
        (prefixCoefficients ell p) terms (List.mem_filter.mp hc).1))
  have hnorm : ∀ c ∈ remTerms, ‖complexIndependentJet word (gapFun c) (G.test.input z)‖ ≤
      (1 + total) * B * Real.exp (-precision * G.test.path.joinCost p z.re) := by
    intro c hc
    have hcTerms := (List.mem_filter.mp hc).1
    have hcJ := (hchildData c hcTerms).2
    have hs := hsmooth _ (terminalTransition_child_atom_mem (C := C) sign p
      (prefixCoefficients ell p) terms hcTerms)
    by_cases hca : a < c
    · have hsub : ∀ q, q.Sublist word →
          ‖complexIndependentJet q
            (v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)))
            (G.test.input z)‖ ≤ B := by
        intro q hq
        rw [hchildJet c hcTerms q]
        exact hbound c hcJ q (G.request.derivatives_sublist word hword q hq) _ (hroomK hinputLarger)
      have hmul := terminalExpMul_jet_norm_le (Fin.natAdd n lastFree) (a-c) hW hs word hxW hsub
      have hweightLe : weight c word ≤ 1 + total := by
        have hinner := Finset.single_le_sum (f := weight c) (fun w _ => hweight c w) hword
        have houter := Finset.single_le_sum
          (f := fun c => ∑ w ∈ G.request.derivatives, weight c w)
          (fun c _ => Finset.sum_nonneg fun w _ => hweight c w) hcJ
        dsimp [total]
        linarith
      have hdecay : Real.exp ((a-c) * Z.re) ≤
          Real.exp (-precision * G.test.path.joinCost p z.re) := by
        apply Real.exp_le_exp.mpr
        have hneg := mul_le_mul_of_nonpos_left hRe (show a-c ≤ 0 by linarith)
        have hg := mul_le_mul_of_nonneg_right (hgapChild c hcJ hca)
          (mul_nonneg hmargin.le hjoin)
        dsimp [precision]
        nlinarith [hneg, hg]
      calc
        _ ≤ weight c word * B * Real.exp ((a-c) * Z.re) := by
          simpa only [hcoord] using hmul
        _ ≤ (1 + total) * B * Real.exp (-precision * G.test.path.joinCost p z.re) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hweightLe hB) hdecay
            (Real.exp_pos _).le (mul_nonneg (by linarith) hB)
    · have hne : c ≠ a := of_decide_eq_true (List.mem_filter.mp hc).2
      have hlt : c < a := lt_of_le_of_ne (le_of_not_gt hca) hne
      have hzero : ∀ q, q.Sublist word →
          ‖complexIndependentJet q
            (v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)))
            (G.test.input z)‖ ≤ 0 := by
        intro q _
        rw [hchildZero c hcTerms hlt q]
        simp
      have hmul := terminalExpMul_jet_norm_le (Fin.natAdd n lastFree) (a-c) hW hs word hxW hzero
      have hle : ‖complexIndependentJet word (gapFun c) (G.test.input z)‖ ≤ 0 := by
        simpa only [mul_zero, zero_mul] using hmul
      exact hle.trans (mul_nonneg (mul_nonneg (by linarith) hB) (Real.exp_pos _).le)
  have hlength : (remTerms.length : ℝ) ≤ (J.card : ℝ) := by
    have hsubset : Tr.truncation.terms ⊆ J := fun c hc =>
      (hchildData c (Finset.mem_toList.mpr hc)).2
    exact_mod_cast (calc
      remTerms.length ≤ terms.length := List.length_filter_le _ _
      _ = Tr.truncation.terms.card := Finset.length_toList _
      _ ≤ J.card := Finset.card_le_card hsubset)
  have hprefactor : (J.card : ℝ) * ((1 + total) * B) ≤ constant := by
    have h1 : (J.card : ℝ) ≤ J.card + 1 := by linarith
    have h2 : (1 + total) * B ≤ (1 + total) * (B + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h := mul_le_mul h1 h2 (mul_nonneg (by linarith) hB) (by positivity : (0:ℝ) ≤ J.card+1)
    dsimp [constant]
    nlinarith [h]
  rw [terminalIndependentJet_listSum remTerms gapFun hW hgapSmooth word hxW]
  calc
    _ ≤ (((remTerms.map fun c => complexIndependentJet word (gapFun c) (G.test.input z)).map
        fun q => ‖q‖).sum) := terminalListNormSum_le _
    _ = (remTerms.map fun c => ‖complexIndependentJet word (gapFun c) (G.test.input z)‖).sum := by
      simp only [List.map_map, Function.comp_def]
    _ ≤ (remTerms.map fun _ =>
        (1+total) * B * Real.exp (-precision * G.test.path.joinCost p z.re)).sum := List.sum_le_sum hnorm
    _ = (remTerms.length : ℝ) *
        ((1+total) * B * Real.exp (-precision * G.test.path.joinCost p z.re)) := by
      simp [mul_assoc]
    _ ≤ (J.card : ℝ) * ((1+total) * B * Real.exp (-precision * G.test.path.joinCost p z.re)) :=
      mul_le_mul_of_nonneg_right hlength
        (mul_nonneg (mul_nonneg (by linarith) hB) (Real.exp_pos _).le)
    _ ≤ constant * Real.exp (-precision * G.test.path.joinCost p z.re) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hprefactor (Real.exp_pos _).le

end Hilbert16.PackageProofs.TerminalIsolation
